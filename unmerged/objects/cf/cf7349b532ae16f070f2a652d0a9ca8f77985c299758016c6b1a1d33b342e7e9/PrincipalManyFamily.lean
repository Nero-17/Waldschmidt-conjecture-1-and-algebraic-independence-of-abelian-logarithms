import Q484.HeightComplex.PrincipalChart
import Q484.JointCrystal.ManyBoxChartBalls
import Q484.HeightComplex.FrameManySafe
namespace Q484.Height.MarkedProjection
open MvPolynomial Filter Topology Q484.PositiveSection
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

variable {I : Type} {K : I → Type} {d : ℕ}

def FrameForms.fwManyPath (A : FrameForms K d) (E : I → EllipticChart K)
    (i : I) (x : Fin d → ℂ) (w : ℂ) : Unit × P K → ℂ :=
  affine (manyEllipticValues E (A.x x) (fun l => A.z l x + (w - A.z i x)) (fun l => A.t l x)
    (fun l j => A.γ l j x - (E l).ζ ((E l).q l j) * (w - A.z i x)))

def fwManyVector (E : I → EllipticChart K) :=
  frameManyW (fun l => (E l).g₂) (fun l j => (E l).Y ((E l).q l j)) ⟨0,fun _ => 1,fun _ => 0,fun _ _ => 0⟩

theorem FrameForms.fwManyPath_center (A : FrameForms K d) (E : I → EllipticChart K)
    (i : I) (x : Fin d → ℂ) :
    A.fwManyPath E i x (A.z i x) = A.manyChart E x := by
  simp [fwManyPath,manyChart,manyValues]

theorem FrameForms.fwManyChain [Finite I] [∀ l, Finite (K l)] [Fintype (Unit × P K)]
    (A : FrameForms K d) (E : I → EllipticChart K) (i : I) (x : Fin d → ℂ)
    (h₀ : ∀ l, (E l).S (A.z l x) ≠ 0)
    (h₁ : ∀ l j, (E l).S (A.z l x + (E l).q l j) ≠ 0)
    (h₂ : ∀ l j, (E l).X (A.z l x) - (E l).X ((E l).q l j) ≠ 0) :
    ∀ᶠ w in 𝓝 (A.z i x), ∀ q : MvPolynomial (Unit × P K) ℂ,
      eval (A.fwManyPath E i x w) (∑ j, (fwManyVector E) j * pderiv j q) =
        deriv (fun y => eval (A.fwManyPath E i x y) q) w := by
  let z := fun l (w : ℂ) => A.z l x + (w - A.z i x)
  let γ := fun (w : ℂ) l j => A.γ l j x - (E l).ζ ((E l).q l j) * (w - A.z i x)
  let a : Frame K ℂ := ⟨0,fun _ => 1,fun _ => 0,fun _ _ => 0⟩
  have hs := frameManySafe (fun l => (E l).S) (fun l => (E l).X) z (fun l => (E l).q l) (A.z i x) (fun l => (E l).hd.continuous)
    (fun l => by simpa [z] using ((E l).hX _ (h₀ l)).continuousAt)
    (fun l => by unfold z; fun_prop) (by simpa [z] using h₀)
    (by simpa [z] using h₁) (by simpa [z] using h₂)
  filter_upwards [hs] with w hw
  have hz (l : I) : HasDerivAt (z l) (a.z l) w := by
    simpa [z,a] using (((hasDerivAt_id' w).sub_const (A.z i x)).const_add (A.z l x))
  have hg (l : I) (j : K l) : HasDerivAt (fun y => γ y l j)
      (a.alpha l j - (E l).ζ ((E l).q l j) * a.z l + (E l).q l j * a.t l) w := by
    simpa [γ,a] using ((((hasDerivAt_id' w).sub_const (A.z i x)).const_mul
      ((E l).ζ ((E l).q l j))).const_sub (A.γ l j x))
  intro q
  refine (framePolynomialDeriv (A.fwManyPath E i x) (fwManyVector E) w ?_ q).deriv.symm
  intro j
  have he := frameManyW_eval (RingHom.id ℂ) (fun l => (E l).g₂) (fun l s => (E l).Y ((E l).q l s)) a
    (A.fwManyPath E i x w) j
  have hm : a.map (RingHom.id ℂ) = a := rfl
  simp only [MvPolynomial.map_id, RingHom.id_apply, hm] at he
  change HasDerivAt _ (eval _ (frameManyW (fun l => (E l).g₂) (fun l s => (E l).Y ((E l).q l s)) a j)) w
  rw [he]
  exact affine_many_deriv E a (fun _ => A.x x) (fun y l => z l y) (fun _ l => A.t l x)
    γ w (hasDerivAt_const _ _) hz (fun _ => hasDerivAt_const _ _) hg hw.1 hw.2.1 hw.2.2 j

#print axioms FrameForms.fwManyChain
end
end Q484.Height.MarkedProjection

namespace Q484.Height.FW
open MarkedProjection MvPolynomial Q484.Smooth Filter Topology
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
variable {I : Type} {K : I → Type} {d : ℕ}

theorem seedManyPath [Fintype I] [∀ i, Fintype (K i)]
    {P₀ : Periods} {E : I → EllipticChart K} {i : I} {S : Finset ℂ}
    (ha : Addition P₀ (E i) i S) (A : FrameForms K d) (x : Fin d → ℂ)
    (h₀ : (E i).S (A.z i x) ≠ 0)
    (h₂ : ∀ j, (E i).X (A.z i x) - (E i).X ((E i).q i j) ≠ 0) :
    ∀ᶠ z in 𝓝 (A.z i x), SeedChart P₀ (E i) i S z (A.fwManyPath E i x z) := by
  have hX := ((E i).hX _ h₀).continuousAt
  have h : ∀ᶠ z in 𝓝 (A.z i x), ∀ j, (E i).X z - (E i).X ((E i).q i j) ≠ 0 :=
    eventually_all.mpr fun j => (hX.sub continuousAt_const).eventually_ne (h₂ j)
  filter_upwards [(E i).hd.continuous.continuousAt.eventually_ne h₀,h] with z hz hn
  have e : A.z i x + (z - A.z i x) = z := by ring
  refine ⟨?_,?_,?_,ha.simple z hz hn,ha.double z hz hn⟩
  · change (E i).X (A.z i x + (z - A.z i x)) = _
    rw [e,ha.wp_eq]
  · change (E i).Y (A.z i x + (z - A.z i x)) = _
    rw [e]
  · intro j
    change ((E i).X (A.z i x + (z - A.z i x)) - (E i).X ((E i).q i j))⁻¹ = _
    rw [e,ha.wp_eq z]

theorem chartManyPoly [Fintype I] [∀ i, Fintype (K i)]
    {P₀ : Periods} {E : I → EllipticChart K} {i : I} {S : Finset ℂ}
    (fw : OneVariable P₀ S) (ha : Addition P₀ (E i) i S) :
    ∃ (C r₀ : ℝ) (d₀ : ℕ) (b h : ℝ),
    1 ≤ C ∧ 0 < r₀ ∧ 0 ≤ b ∧ 0 ≤ h ∧
    ∀ (A : FrameForms K d) (X : Set (Fin d → ℂ)) (L : ℂ → ℂ)
      (r B : ℝ) (M D : ℕ) (H δ : ℝ),
    Hyp P₀ S L r B → r ≤ r₀ → 1 ≤ B → 1 ≤ M →
    (∀ x ∈ X, ∀ l, (E l).S (A.z l x) ≠ 0) →
    (∀ x ∈ X, ∀ l j, (E l).S (A.z l x + (E l).q l j) ≠ 0) →
    (∀ x ∈ X, ∀ l j, (E l).X (A.z l x) - (E l).X ((E l).q l j) ≠ 0) →
    (∀ x ∈ X, away P₀ S (4*r) (A.z i x)) →
    (M+1)*d₀ ≤ D →
    (terms S M).card * (C * B * h *
      (max 1 ((Fintype.card (Unit × P K) : ℝ)*b*d₀))^M) ≤ H →
    C * B * (1/2)^M ≤ δ →
    ∃ q : MvPolynomial (Unit × P K) ℂ, q.totalDegree ≤ D ∧ simplexMass q ≤ H ∧
      ∀ x : X, ‖eval (A.manyChart E x) q - L (A.z i x)‖ ≤ δ := by
  obtain ⟨C,r₀,hC,hr,hpoly⟩ := hpolyLocal fw
  obtain ⟨p,n,h,hh,hdeg,hm,he⟩ := seed_polynomials P₀ (E i) i S ha.cover ha.evenX
  let d₀ := n + ∑ j, ((fwManyVector E) j).totalDegree
  let b := ∑ j, simplexMass ((fwManyVector E) j)
  have hb : 0 ≤ b := Finset.sum_nonneg (fun _ _ => simplexMass_nonneg _)
  refine ⟨C,r₀,d₀,b,h,hC,hr,hb,hh,?_⟩
  intro A X L r B M D H δ hL hsmall hB hM h₀ h₁ h₂ haw hD hH hδ
  have hv (j : Unit × P K) : simplexMass ((fwManyVector E) j) ≤ b :=
    Finset.single_le_sum (f := fun l => simplexMass ((fwManyVector E) l))
      (fun _ _ => simplexMass_nonneg _) (Finset.mem_univ j)
  have hd (j : Unit × P K) : ((fwManyVector E) j).totalDegree ≤ d₀ :=
    (Finset.single_le_sum (f := fun l => ((fwManyVector E) l).totalDegree)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans (Nat.le_add_left _ _)
  have ht := hpoly L r B hL hsmall hB M hM X (Unit × P K)
    (fun x => A.z i x) (fun x => A.fwManyPath E i x) (fwManyVector E) p d₀ D b h H δ hb hh
    (fun x => haw x x.property)
  obtain ⟨q,hq,hq',herr⟩ := ht (fun x =>
    (A.fwManyChain E i x (h₀ x x.property) (h₁ x x.property) (h₂ x x.property)).and
      ((seedManyPath ha A x (h₀ x x.property i) (h₂ x x.property i)).mono
        fun z hz => he z _ hz M))
    hv hd (fun j hj => (hdeg M j hj).trans (Nat.le_add_right _ _)) (hm M) hD hH hδ
  refine ⟨q,hq,hq',fun x => ?_⟩
  simpa only [FrameForms.fwManyPath_center] using herr x

#print axioms chartManyPoly
end
end Q484.Height.FW
namespace Q484.Height.FW
open MarkedProjection MvPolynomial Q484.Smooth
noncomputable section
set_option maxHeartbeats 2100000
set_option maxRecDepth 8192
variable {I : Type} [Fintype I] {K : I → Type} [∀ i, Fintype (K i)] {d : ℕ}

theorem chartManyFamily (P₀ : I → Periods) (E : I → EllipticChart K) (S : I → Finset ℂ)
    (fw : ∀ i, OneVariable (P₀ i) (S i)) (ha : ∀ i, Addition (P₀ i) (E i) i (S i)) :
    ∃ (C r₀ : I → ℝ) (d₀ : I → ℕ) (b h : I → ℝ),
    (∀ i, 1 ≤ C i ∧ 0 < r₀ i ∧ 0 ≤ b i ∧ 0 ≤ h i) ∧
    ∀ (ι : Type) (A : FrameForms K d) (X : Set (Fin d → ℂ)) (L : ι → I → ℂ → ℂ)
      (r : ℝ) (B : I → ℝ) (M D : ℕ) (H U : ℝ),
    (∀ u i, Hyp (P₀ i) (S i) (L u i) r (B i)) →
    (∀ i, r ≤ r₀ i) → (∀ i, 1 ≤ B i) → 1 ≤ M →
    (∀ x ∈ X, A.manySafe E x) →
    (∀ i, ∀ x ∈ X, away (P₀ i) (S i) (4*r) (A.z i x)) →
    (∀ i, (M+1)*d₀ i ≤ D) →
    (∀ i, (terms (S i) M).card * (C i * B i * h i *
      (max 1 ((Fintype.card (Unit × P K) : ℝ)*b i*d₀ i))^M) ≤ H) →
    (∀ i, C i * B i ≤ U) →
    (∀ u i (x : X), ‖L u i (A.z i x)‖ ≤ U) ∧
    ∀ u i, ∃ q : MvPolynomial (Unit × P K) ℂ, q.totalDegree ≤ D ∧ simplexMass q ≤ H ∧
      ∀ x : X, ‖eval (A.manyChart E x) q - L u i (A.z i x)‖ ≤ U * (1/2 : ℝ)^M := by
  choose C r₀ d₀ b h ht using fun i => chartManyPoly (E := E) (d := d) (fw i) (ha i)
  refine ⟨C,r₀,d₀,b,h,fun i =>
    ⟨(ht i).1,(ht i).2.1,(ht i).2.2.1,(ht i).2.2.2.1⟩,?_⟩
  intro ι A X L r B M D H U hL hr hB hM hs haw hd hm hu
  constructor
  · intro u i x
    have hz : away (P₀ i) (S i) r (A.z i x) :=
      fun a hj k => le_trans (by linarith [(hL u i).small.1] : r ≤ 4*r)
        (haw i x x.property a hj k)
    exact ((hL u i).bound _ hz).trans
      ((le_mul_of_one_le_left (zero_le_one.trans (hB i)) (ht i).1).trans (hu i))
  · intro u i
    exact (ht i).2.2.2.2 A X (L u i) r (B i) M D H _ (hL u i) (hr i) (hB i) hM
      (fun x hx => (hs x hx).1) (fun x hx => (hs x hx).2.1) (fun x hx => (hs x hx).2.2)
      (haw i) (hd i) (hm i) (mul_le_mul_of_nonneg_right (hu i) (by positivity))

#print axioms chartManyFamily
end
end Q484.Height.FW
