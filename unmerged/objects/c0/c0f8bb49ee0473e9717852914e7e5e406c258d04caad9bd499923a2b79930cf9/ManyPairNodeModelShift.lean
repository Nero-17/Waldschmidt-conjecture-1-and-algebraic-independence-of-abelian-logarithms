import Q484.SingleCrystal.DyadicStreamNodeOrbit
import Q484.JointCrystal.ManyPairOrbitReadyShift
namespace Q484.JointCrystal
open Q484.CompareFull Q484.CrystalFull Q484.Readout Q484.HeightGrid Q484.Crystal Q484.Criterion Q484.Signed Q484.Height MvPolynomial
open Q484.Smooth Q484.General Q484.Scales Q484.Stopping Q484.Upper Q484.Compression Module Filter
open scoped Classical NumberField
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192

open Q484.NodeVary Q484.Tensor Q484.FourierCut Q484.Local Q484.Corners Q484.TraceNext Q484.Arch
set_option backward.isDefEq.respectTransparency true
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 12000000
theorem manyPairNodeModelShift {S I J : Type} [Fintype S] [DecidableEq S] [Nonempty S]
    {r b d l : ℕ} (h : Fin d ≃ Letter S) {e : Words S r} {v : Words S r → ℂ}
    {G : Set (Words S r → ℤ)} {j q : ℕ → ℕ} {pool : ℕ → Finset ℕ}
    (hr : 0 < r) (hb : 100*(d^(2*r))*(2*r) ≤ b) (c : Words S r → ℚ) (b₀ : ℕ)
    (hs : ∀ᶠ t in atTop, DenseSelectedAt e v G (2*r) l b (d^(2*r)) t (j t) (q t) (pool t))
    (hp : ∀ᶠ t in atTop, pool t = Q484.Main.primeWindowSet (window b t (j t)))
    (p : MvPolynomial (Empty ⊕ Slots S) ℚ) (U : Frame ℂ) (hf : U.det ≠ 0) (anchor : S → Fin 5 → ℕ) :
    ∃ E : ℕ, ∀ᶠ t in atTop,
    let F := stageSystem v G (d^(2*r)) (level b (d^(2*r))) (cutoff b) t (j t)
    let m := Q484.Main.sampledIndex F (pool t) (q t)
    let N := m^(2*r)
    ∀ {D : ℕ}, 1 ≤ D → ∀ (a : ManyNode S D), manyNodeNat a = anchor →
    equationSpace ℂ F ⊓ LinearMap.ker (rationalFunctional ℂ c) < equationSpace ℂ F →
    ∀ y : ManyNode S D → Words S r → ℂ, (∀ i, y i ∈ equationSpace ℂ F) →
    (∀ i, rationalFunctional ℂ c (y i) = 0) →
    (∀ i, ‖manyPhysicalJet r U (manyGridValue p) a i - y i‖ ≤ ((2:ℝ)^(m^4))⁻¹) →
    ∀ [∀ l : ↥(pool t), Fact l.val.Prime] [NeZero N] (hq : q t ∣ N)
        (hl : ∀ l : ↥(pool t), l.val ∣ N)
        (W : ∀ l : ↥(pool t), Submodule (ZMod l.val) (Words S r → ZMod l.val))
        (hc : ∀ l : ↥(pool t), IsCompl (reducedEquationLattice l.val F) (W l))
        (z : ∀ l : ↥(pool t), W l →ₗ[ZMod l.val] reducedEquationLattice l.val F)
        {K Base : Type} [Field K] [NumberField K] [Field Base] [NumberField Base]
        [Algebra Base K] [IsScalarTower ℚ Base K] [FiniteDimensional Base K] [IsGalois Base K]
        [Algebra Base ℂ] (τ : K →ₐ[ℚ] ℂ) (hτ : ∀ a : Base, τ (algebraMap Base K a) = algebraMap Base ℂ a)
        (ρ : (K ≃ₐ[Base] K) →* CoordinateAut (Q484.CrystalFull.Letter S) N)
        (enum : Fin (d^(2*r)) ≃ Words S r)
        {size J₀ side : ℕ} {β₀ : Type} [Fintype β₀] {z₀ power R : ℝ}
        (lift : S × Fin 5 ↪ MarkParam I J) (hL₀ : size ≤ D+1) (hsize : size ≤ m^b₀),
      let S₀ := samplingSubgroup e (pool t) hq hl (fun l => pulledGraph (hc l) (z l))
      let deg₀ := Q484.Scales.degree b t (j t)
      let a₀ := 1/(b:ℝ)
      let M := m
      let j := 2*r
      let b := d^j
      let G := Multiplicative (Fin d → ZMod N)
      let ψ := fun g : K ≃ₐ[Base] K => (Q484.Quant.orbitEmbedding τ g).toRingHom
      let r₀ := Equiv.arrowCongr (Equiv.refl (Fin j)) h
      let w := (streamDirectionGrid h lift r p a K).coeff
      ∀ (places : Finset (Ideal (𝓞 K))) (shift : ↥places → Equiv.Perm G)
    (mat : ↥places → (K ≃ₐ[Base] K) → CoordinateAut (Q484.CrystalFull.Letter S) N)
      (poly : ↥places → BoundedFrequency d M → G → (Fin d → ℕ) → MvPolynomial (MarkParam I J) K)
      (jets : ∀ (v₀ : ↥places) (node : MarkParam I J → Fin size) (g₀ : (K ≃ₐ[Base] K)),
      let y := streamDirectionSmallNode lift hL₀ node
      let M₁ := manyBoxBasis h U (fun s => U * manyNodeMatrix ℂ y s)
      ∃ (Wmax : ℝ) (L H bits : ℕ)
        (bad chart : Finset (Fin d → ZMod N)) (keep : (Fin d → ZMod N) → Prop)
        (Ω : Set (Fin d → ℝ)) (η : ℝ) (σ : Type) (chartMap : (Fin d → ℂ) → σ → ℂ),
      Wmax ≤ 2^(precision a₀ M (deg₀)*R^(10*z₀)) ∧
      (
      let t₀ := Fintype.card (Fin j × β₀)
      let mass := (2*(M:ℝ)^2+1)^d*(2:ℝ)^H
      2 ≤ R ∧ 4*⌈R⌉₊^3*t₀ ≤ ⌈R⌉₊^8 ∧ 0 < side ∧ side ≤ N ∧
      (∀ {k₃ : ℕ}, (Fin k₃ ≃ Fin j × β₀ × Fin d) → 4*⌈R⌉₊^3*(4*k₃*L) ≤ side) ∧
      0 ≤ Wmax ∧ (L ≤ M^2 → mass^t₀ ≤ Wmax ∧
        (t₀:ℝ)*(1/2:ℝ)^bits*(mass*(1+fourierRowBound (symbolDirections M₁)*L)^J₀+
          (1/2:ℝ)^bits)^(t₀-1) ≤ (2:ℝ)^(-3*(precision a₀ M (deg₀))*R^power))) ∧
      L ≤ M ^ 2 ∧
      bad.card * ⌊R⌋₊ ^ 40 ≤ Fintype.card ((Fin d → ZMod N)) ∧
      chart.card * ⌊R⌋₊ ^ 40 ≤ Fintype.card ((Fin d → ZMod N)) ∧
      (∀ y ∉ chart, keep y) ∧
      (∀ y ∉ bad, 3 * η ≤ Metric.infDist (Q484.FourierCut.gridPoint (torsionEquiv d N y)) Ωᶜ) ∧
      (let y := fun i => ((node i).val : K)
       let perm := (curveBoxTransport (manyNodeBoxMatrix N h (mat v₀ g₀)).val (manyNodeBoxMatrix N h (mat v₀ g₀)).isUnit).toEquiv
      retainedJets Ω η L H bits J₀ (symbolDirections M₁) (conjugatePolynomial ((ψ g₀)) 1 chartMap) ∧
      ∀ u, ∃ p : MvPolynomial σ K,
        retainedJets Ω η L H bits J₀ (symbolDirections M₁) (conjugatePolynomial ((ψ g₀)) p chartMap) ∧
        ∀ a : G, keep a.toAdd →
          3 * η ≤ Metric.infDist (Q484.FourierCut.gridPoint (torsionEquiv d N (perm a.toAdd))) Ωᶜ →
          ∀ i : Fin d → ℕ, (∑ j, i j) ≤ J₀ →
          (ψ g₀) (MvPolynomial.eval y (poly v₀ u (shift v₀ a) i)) =
            holoMultiDeriv (symbolDirections M₁) i (conjugatePolynomial ((ψ g₀)) p chartMap)
              (fun j => (Q484.FourierCut.gridPoint (torsionEquiv d N (perm a.toAdd)) j : ℂ)) / ∏ j, ((i j).factorial : ℂ)) ),
    ∀ v₀ : ↥places, ∀ (node : MarkParam I J → Fin size) (φ : K →ₐ[Base] ℂ),
      ∃ (g₀ : (K ≃ₐ[Base] K)) (M₁ : Matrix (Fin d) (Fin d) ℂ)
        (Wmax : ℝ) (L H bits : ℕ)
        (bad chart : Finset (Fin d → ZMod N)) (keep : (Fin d → ZMod N) → Prop)
        (Ω : Set (Fin d → ℝ)) (η : ℝ) (σ : Type) (chartMap : (Fin d → ℂ) → σ → ℂ),
      True ∧ ψ g₀ = φ.toRingHom ∧
      Wmax ≤ 2^(precision a₀ M (deg₀)*R^(10*z₀)) ∧
      (
      let t₀ := Fintype.card (Fin j × β₀)
      let mass := (2*(M:ℝ)^2+1)^d*(2:ℝ)^H
      2 ≤ R ∧ 4*⌈R⌉₊^3*t₀ ≤ ⌈R⌉₊^8 ∧ 0 < side ∧ side ≤ N ∧
      (∀ {k₃ : ℕ}, (Fin k₃ ≃ Fin j × β₀ × Fin d) → 4*⌈R⌉₊^3*(4*k₃*L) ≤ side) ∧
      0 ≤ Wmax ∧ (L ≤ M^2 → mass^t₀ ≤ Wmax ∧
        (t₀:ℝ)*(1/2:ℝ)^bits*(mass*(1+fourierRowBound (symbolDirections M₁)*L)^J₀+
          (1/2:ℝ)^bits)^(t₀-1) ≤ (2:ℝ)^(-3*(precision a₀ M (deg₀))*R^power))) ∧
      L ≤ M ^ 2 ∧
      bad.card * ⌊R⌋₊ ^ 40 ≤ Fintype.card ((Fin d → ZMod N)) ∧
      chart.card * ⌊R⌋₊ ^ 40 ≤ Fintype.card ((Fin d → ZMod N)) ∧
      (∀ y ∉ chart, keep y) ∧
      (∀ y ∉ bad, 3 * η ≤ Metric.infDist (Q484.FourierCut.gridPoint (torsionEquiv d N y)) Ωᶜ) ∧
      (let y := fun i => ((node i).val : K)
       let perm := (curveBoxTransport (manyNodeBoxMatrix N h (mat v₀ g₀)).val (manyNodeBoxMatrix N h (mat v₀ g₀)).isUnit).toEquiv
      retainedJets Ω η L H bits J₀ (symbolDirections M₁) (conjugatePolynomial ((ψ g₀)) 1 chartMap) ∧
      ∀ u, ∃ p : MvPolynomial σ K,
        retainedJets Ω η L H bits J₀ (symbolDirections M₁) (conjugatePolynomial ((ψ g₀)) p chartMap) ∧
        ∀ a : G, keep a.toAdd →
          3 * η ≤ Metric.infDist (Q484.FourierCut.gridPoint (torsionEquiv d N (perm a.toAdd))) Ωᶜ →
          ∀ i : Fin d → ℕ, (∑ j, i j) ≤ J₀ →
          (ψ g₀) (MvPolynomial.eval y (poly v₀ u (shift v₀ a) i)) =
            holoMultiDeriv (symbolDirections M₁) i (conjugatePolynomial ((ψ g₀)) p chartMap)
              (fun j => (Q484.FourierCut.gridPoint (torsionEquiv d N (perm a.toAdd)) j : ℂ)) / ∏ j, ((i j).factorial : ℂ)) ∧
      let ι := Fin j → Q484.CrystalFull.Letter S
      let Sg := S₀.map (orderedTensor (ZMod N) (Q484.CrystalFull.Letter S) j (mat v₀ g₀)).toAddEquiv.toAddMonoidHom
      let B := fun _ : Fin j => M₁
      let direction := fun l => ψ g₀ (MvPolynomial.eval (fun i => ((node i).val : K)) (w l))
      ∃ (n₀ : ℕ) (A' : Matrix ι (Fin n₀) ℤ) (enum : Fin b ≃ ι)
        (B' : Matrix (Fin n₀) ι ℤ) (L : Fin j → Matrix (Fin d) (Fin d) ℂ) (u : Fin n₀ → ℂ),
      let v := fun t y => A' (enum y) t
      0 < n₀ ∧ n₀ ≤ b ∧ B' * A' = 1 ∧
      (∀ g, ‖direction g‖ ≤ (M:ℝ)^E) ∧
      (∀ t, L t * B t = 1) ∧ (∀ t i j, ‖B t i j‖ ≤ (M:ℝ)^E) ∧
      (∀ t i j, ‖L t i j‖ ≤ (M:ℝ)^E) ∧ (∀ t, ‖u t‖ ≤ (2:ℝ)^(M^2)) ∧
      (∀ g, ‖globalFullTransform B direction g - ∑ t, (A' (r₀ g) t : ℂ)*u t‖ ≤ ((2:ℝ)^(M^4))⁻¹) ∧
      Sg.index = M ∧
      (deg₀ : ℝ)^((1/2:ℝ) + 2*a₀*j*(n₀ : ℝ)) * (∏ j, ‖v j‖) ≤
        ((Sg ⊔ (ColumnMap N A').range).index : ℝ) := by
  obtain ⟨E,run⟩ := manyPairOrbitReadyShift (I:=I) (J:=J) h hr hb c b₀ hs hp p U hf anchor
  refine ⟨E,?_⟩
  filter_upwards [run] with t ready
  intro F m N D hD a ha lt y hy hz near
  intro _ _ hq hl W hc z K Base _ _ _ _ _ _ _ _ _ τ hτ ρ enum size J₀ side β₀ _ z₀ power R lift hL₀ hsize
  intro S₀ deg₀ a₀ M j' b' G' ψ r₀ w places shift mat poly jets v₀ node φ
  have ho := ready hD a ha lt y hy hz near hq hl W hc z τ hτ φ
    (fun g => orderedTensor (ZMod N) (Q484.CrystalFull.Letter S) (2*r) (mat v₀ g)) enum
  refine ho.elim fun g₀ hg => ?_
  have hj := jets v₀ node g₀
  refine hj.elim fun Wmax hj => ?_
  refine hj.elim fun L hj => ?_
  refine hj.elim fun H hj => ?_
  refine hj.elim fun bits hj => ?_
  refine hj.elim fun bad hj => ?_
  refine hj.elim fun chart hj => ?_
  refine hj.elim fun keep hj => ?_
  refine hj.elim fun Ω hj => ?_
  refine hj.elim fun η hj => ?_
  refine hj.elim fun σ hj => ?_
  refine hj.elim fun chartMap hj => ?_
  obtain ⟨hmax,budget,hL,hsmall,hchart,hk,hpoint,hjet⟩ := hj
  refine ⟨g₀,manyBoxBasis h U (fun s => U * manyNodeMatrix ℂ (streamDirectionSmallNode lift hL₀ node) s),
    Wmax,L,H,bits,bad,chart,keep,Ω,η,σ,chartMap,trivial,hg.1,hmax,budget,hL,hsmall,hchart,hk,hpoint,hjet,?_⟩
  exact hg.2 lift hL₀ node hsize

#print axioms manyPairNodeModelShift
end Q484.JointCrystal

