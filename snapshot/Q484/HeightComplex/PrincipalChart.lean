import Q484.HeightComplex.FrameChain
import Q484.HeightComplex.BadSeed
import Q484.HeightComplex.PrincipalLocal

namespace Q484.Height.FW
open MarkedProjection MvPolynomial Q484.Smooth Filter Topology
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
variable {I : Type} {K : I → Type} {d : ℕ}

structure Addition (P₀ : Periods) (E : EllipticChart K) (i : I) (S : Finset ℂ) : Prop where
  wp_eq : ∀ z, E.X z = wp P₀ z
  cover : ∀ u ∈ S, u ≠ 0 → ∃ j, u = E.q i j ∨ u = -E.q i j
  evenX : ∀ j, E.X (-E.q i j) = E.X (E.q i j)
  simple : ∀ z, E.S z ≠ 0 → (∀ j, E.X z - E.X (E.q i j) ≠ 0) →
    ∀ u ∈ S, u ≠ 0 → zeta P₀ (z-u) - zeta P₀ z + zeta P₀ u =
      (E.Y z + E.Y u) / (2 * (wp P₀ z - E.X u))
  double : ∀ z, E.S z ≠ 0 → (∀ j, E.X z - E.X (E.q i j) ≠ 0) →
    ∀ u ∈ S, u ≠ 0 → wp P₀ (z-u) =
      ((E.Y z + E.Y u) / (2 * (wp P₀ z - E.X u)))^2 - wp P₀ z - E.X u

theorem seedPath [Fintype I] [∀ i, Fintype (K i)]
    {P₀ : Periods} {E : EllipticChart K} {i : I} {S : Finset ℂ}
    (ha : Addition P₀ E i S) (A : FrameForms K d) (x : Fin d → ℂ)
    (h₀ : E.S (A.z i x) ≠ 0)
    (h₂ : ∀ j, E.X (A.z i x) - E.X (E.q i j) ≠ 0) :
    ∀ᶠ z in 𝓝 (A.z i x), SeedChart P₀ E i S z (A.fwPath E i x z) := by
  have hX := (E.hX _ h₀).continuousAt
  have h : ∀ᶠ z in 𝓝 (A.z i x), ∀ j, E.X z - E.X (E.q i j) ≠ 0 :=
    eventually_all.mpr fun j => (hX.sub continuousAt_const).eventually_ne (h₂ j)
  filter_upwards [E.hd.continuous.continuousAt.eventually_ne h₀,h] with z hz hn
  have e : A.z i x + (z - A.z i x) = z := by ring
  refine ⟨?_,?_,?_,ha.simple z hz hn,ha.double z hz hn⟩
  · change E.X (A.z i x + (z - A.z i x)) = _
    rw [e,ha.wp_eq]
  · change E.Y (A.z i x + (z - A.z i x)) = _
    rw [e]
  · intro j
    change (E.X (A.z i x + (z - A.z i x)) - E.X (E.q i j))⁻¹ = _
    rw [e,ha.wp_eq z]

theorem chartPoly [Fintype I] [∀ i, Fintype (K i)]
    {P₀ : Periods} {E : EllipticChart K} {i : I} {S : Finset ℂ}
    (fw : OneVariable P₀ S) (ha : Addition P₀ E i S) :
    ∃ (C r₀ : ℝ) (d₀ : ℕ) (b h : ℝ),
    1 ≤ C ∧ 0 < r₀ ∧ 0 ≤ b ∧ 0 ≤ h ∧
    ∀ (A : FrameForms K d) (X : Set (Fin d → ℂ)) (L : ℂ → ℂ)
      (r B : ℝ) (M D : ℕ) (H δ : ℝ),
    Hyp P₀ S L r B → r ≤ r₀ → 1 ≤ B → 1 ≤ M →
    (∀ x ∈ X, ∀ l, E.S (A.z l x) ≠ 0) →
    (∀ x ∈ X, ∀ l j, E.S (A.z l x + E.q l j) ≠ 0) →
    (∀ x ∈ X, ∀ l j, E.X (A.z l x) - E.X (E.q l j) ≠ 0) →
    (∀ x ∈ X, away P₀ S (4*r) (A.z i x)) →
    (M+1)*d₀ ≤ D →
    (terms S M).card * (C * B * h *
      (max 1 ((Fintype.card (Unit × P K) : ℝ)*b*d₀))^M) ≤ H →
    C * B * (1/2)^M ≤ δ →
    ∃ q : MvPolynomial (Unit × P K) ℂ, q.totalDegree ≤ D ∧ simplexMass q ≤ H ∧
      ∀ x : X, ‖eval (A.chart E x) q - L (A.z i x)‖ ≤ δ := by
  obtain ⟨C,r₀,hC,hr,hpoly⟩ := hpolyLocal fw
  obtain ⟨p,n,h,hh,hdeg,hm,he⟩ := seed_polynomials P₀ E i S ha.cover ha.evenX
  let d₀ := n + ∑ j, (E.fwVector j).totalDegree
  let b := ∑ j, simplexMass (E.fwVector j)
  have hb : 0 ≤ b := Finset.sum_nonneg (fun _ _ => simplexMass_nonneg _)
  refine ⟨C,r₀,d₀,b,h,hC,hr,hb,hh,?_⟩
  intro A X L r B M D H δ hL hsmall hB hM h₀ h₁ h₂ haw hD hH hδ
  have hv (j : Unit × P K) : simplexMass (E.fwVector j) ≤ b :=
    Finset.single_le_sum (f := fun l => simplexMass (E.fwVector l))
      (fun _ _ => simplexMass_nonneg _) (Finset.mem_univ j)
  have hd (j : Unit × P K) : (E.fwVector j).totalDegree ≤ d₀ :=
    (Finset.single_le_sum (f := fun l => (E.fwVector l).totalDegree)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans (Nat.le_add_left _ _)
  have ht := hpoly L r B hL hsmall hB M hM X (Unit × P K)
    (fun x => A.z i x) (fun x => A.fwPath E i x) E.fwVector p d₀ D b h H δ hb hh
    (fun x => haw x x.property)
  obtain ⟨q,hq,hq',herr⟩ := ht (fun x =>
    (A.fwChain E i x (h₀ x x.property) (h₁ x x.property) (h₂ x x.property)).and
      ((seedPath ha A x (h₀ x x.property i) (h₂ x x.property i)).mono
        fun z hz => he z _ hz M))
    hv hd (fun j hj => (hdeg M j hj).trans (Nat.le_add_right _ _)) (hm M) hD hH hδ
  refine ⟨q,hq,hq',fun x => ?_⟩
  simpa only [FrameForms.fwPath_center] using herr x

#print axioms chartPoly
end
end Q484.Height.FW
