import Q484.SingleCrystal.ChainTowerPlaces
import Q484.SingleCrystal.ChainPowerParameters
import Q484.SingleCrystal.ChainVariableEventual
import Q484.SingleCrystal.ChainVariableTests
import Q484.SingleCrystal.ChainVariableLocal
open Q484.Scales Filter
open Q484.Projection
open CategoryTheory AlgebraicGeometry NumberField Q484.Main
open Q484.Geometry Q484.AddSection Q484.AddGraph Q484.AddChange Q484.Readout
open Q484.Projection.ProjectiveChart
open Q484.Division Finset Module
open scoped CategoryTheory.MonObj Fin.CommRing Classical

namespace Q484.JointCrystal
open Q484.Smooth Q484.MovingCompare Q484.Arch
open scoped NumberField
open Q484.Local Q484.Crystal

set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 900000
set_option maxRecDepth 8192

variable {K I ρ : Type} [Field K] [NumberField K] {A : AbelianVariety K}
    (E : VectorExtension A) (e : A.variety.left ⟶ space I K)
    [IsClosedImmersion e] (he : e ≫ projection I K = A.variety.hom)
    (i : I) {x₀ : fieldSource K ⟶ E.total} [Fintype ρ]
    (C : RegularChart E.total x₀ ρ)
    (hU : C.U = E.projection.left ⁻¹ᵁ (e ⁻¹ᵁ U K i))

include he hU in
theorem curveVariableChosen [Fintype I] {L : Type} [Field L] [CharZero L]
    [IsAlgClosed L] [Algebra K L] (count : powerTorsionSource K L)
    {M : Type} [Fintype M] [DecidableEq M] [Nonempty M] (pt : M → E.points) (hn : Nonempty (e ⁻¹ᵁ U K i))
    (hdim : Module.finrank K (lieSpace A.variety A.origin) = 1)
    (hggk : GGKComparison (K := K) A)
    {Ω U₀ : Type} [Field Ω] [Algebra K Ω] [NontriviallyNormedField U₀] [Algebra K U₀]
    [IsAlgClosed U₀] [IsUltrametricDist U₀]
    (expMap : (Fin 2 → U₀) → E.ambientPoints U₀) (v : M → Fin 2 → U₀)
    {k : ℕ} {m degree : ℕ → ℕ} {tower : ℕ → IntermediateField K Ω}
    {points : ∀ j, M → fieldRows E.total (tower j)}
    {labels : ∀ j, (Fin 2 → ZMod (m j ^ k)) →+ fieldRows E.total (tower j)}
    (p : ℕ) [Fact p.Prime] [(Ideal.span {(p : ℤ)}).IsMaximal] (hpn : ‖(p : U₀)‖ = (p : ℝ)⁻¹)
    (place : Ideal (𝓞 K)) [place.IsMaximal] [place.LiesOver (Ideal.span {(p : ℤ)})]
    (heq : place = markedPlace (algebraMap K U₀)) (bound₀ : ℝ)
    (rows : ∀ a, receivingRows E expMap (v a) C.U C.coord bound₀ k m tower (fun j => points j a) labels)
    (scale : PaperScale m degree) (hk : 0 < k) {degreeBound : ℕ}
    (size : ∀ᶠ j in atTop, finrank K (tower j) ≤ (m j ^ k)^degreeBound)
    {d : ℕ} {J₀ : Type} (h : Fin d ≃ Col M J₀)
    (params : E.parameters (Fin 2)) (hc : E.goodParameters params)
    (bost : ∀ σ : K →+* ℂ, letI := σ.toAlgebra; bostPeriods E)
    (hi : e ⁻¹ᵁ U K i ≠ ⊥) (hC : (E.projection.left ≫ e) ⁻¹ᵁ U K i ≤ C.U) :
    ∃ (c e₀ r₀ : ℕ) (H₀ G : ℝ), 0 ≤ H₀ ∧ 0 ≤ G ∧ bound₀ ≤ (p:ℝ)^e₀ ∧
    ∀ᶠ j : ℕ in atTop,
    let N := m j ^ k
    let R := smoothR (m j)
    let Q := points j
    let label := labels j
    ∀ [NeZero N] [NumberField (tower j)] [FiniteDimensional K (tower j)]
      {P : Type} [Fintype P] [DecidableEq P] [Nonempty P]
      (σ : (tower j) →ₐ[K] L),
    Function.Injective label → (∀ a, N • Q a = restrictPoints E.total (fieldPointArrow K (tower j)) (pt a)) →
    let src := curveMarkedSource (N := N) h
    ∀ {W : Type} [Fintype W] {l : ℕ} (S : Finset (Fin l → ℕ)) (mark : W → M)
    (den : M → FullGrid (Fin 2) N → Ideal (𝓞 (tower j)))
    (A : M → FullGrid (Fin 2) N → InfinitePlace (tower j) → ℝ) (bits D a b₀ J m₀ : ℕ)
    {B δ₀ r M₁ Hf Ha : ℝ} (hb : 0 < b₀) (hr : 0 < r) (hr' : r ≤ 1)
    (hM : 1 ≤ M₁) (hB : 0 ≤ B) (hI : ∀ u x, den u x ≠ ⊥)
    (hf : ∀ u x, normalizedLogNorm (den u x) ≤ Hf)
    (ha : ∀ u x v, 0 ≤ A u x v) (hc : ∀ u x, coefficientCost ∅ (fun _ => 0) (A u x) ≤ Ha)
    (hh : ∀ u x (v : InfinitePlace (tower j)), rowHeight C (Q u) label x v.embedding ≤ 2 * Real.exp (A u x v))
    (δ : W → ℂ) (hδ : ∀ w, ‖δ w‖ ≤ δ₀),
    let Y := ↥S × Multiplicative (Fin d → ZMod N)
    let idx : Y ≃ (Fin d → ZMod N) × ↥S := (Equiv.prodComm _ _).trans
      (Equiv.prodCongr Multiplicative.toAdd (Equiv.refl _))
    ∀ (letters : W → Matrix Y Y (tower j)),
    (∀ w, ∃ coeff, letters w = shiftedJet S idx 1 coeff) →
    (∀ w y z, IdealClears (letterIdeal (den (mark w) (src (mark w) (idx y).1)) bits D a b₀ J) (letters w y z)) →
    (∀ w (ψ : (tower j) →+* ℂ) y z, ‖ψ (letters w y z)‖ ≤
        (((D : ℝ) + 1) ^ Fintype.card (Unit ⊕ (Option (Fin 2) × ρ)) *
          (B * Real.exp ‖δ w‖ + 2 / (2 : ℝ)^bits)) *
        ((rowHeight C (Q (mark w)) label (src (mark w) (idx y).1) ψ * 2 ^ 2)^D /
          rowGridRadius C (Q (mark w)) label (src (mark w) (idx y).1) ψ r M₁ m₀ ^ J)) →
      ∀ (fw : complexBallApproximation (tower j)) (hsz : Fintype.card P = ⌈R^31⌉₊^2)
      (hn : ¬p ∣ N),
    (∀ u x, maximalRow C (Q u) label x (den u x)) →
    let X := (r₀:ℝ)*Real.log N
    (e₀:ℝ)*Real.log p ≤ Hf → X ≤ Ha →
    Fintype.card M * (H₀*(1+Real.log N)+3*((Fintype.card P).choose 2:ℝ)*G) ≤ Hf - Real.log N →
    let k := Fintype.card (Unit ⊕ (Option (Fin 2) × ρ))
    let H := letterCost bits D a b₀ J 2 k m₀ B δ₀ r M₁ Hf Ha
    let aMax := (letterArchCost D J bits 2 k m₀ B δ₀ r M₁ + ((D:ℝ)+J*m₀)*X)/Real.log 2
    ∀ (B₀ m exponent : ℕ), 0 ≤ H → ballThreshold (tower j) + Fintype.card P * (Fintype.card M * H) ≤ B₀ * Real.log 2 →
    aMax ≤ m*R^(exponent+72) → (B₀:ℝ) ≤ m*R^(exponent+72) → Fintype.card M * (2*H/Real.log 2) ≤ m*R^(exponent+72) →
    Nonempty (CurveShiftInput m exponent c R letters) := by
  obtain ⟨cap,c₀,e₀,r₀,H₀,G,ε,hε,hH,hG,hB₀,run⟩ :=
    curveVariableEventual E e he i C hU count pt hn hdim hggk expMap v p hpn place heq bound₀ rows
      scale hk params hc bost hi hC
  obtain ⟨c,hcT,hcM,sel⟩ := curve_power_parameters scale hk hε (degreeBound+1) d
    (Fintype.card M) c₀ (Fintype.card (CurveBoxBlock M)) cap
  refine ⟨c,e₀,r₀,H₀,G,hH,hG,hB₀,?_⟩
  filter_upwards [run,sel,curveTowerPlacesEventually p place scale hk tower size] with j hj hsel hplaces
  intro N R Q label _ _ _ P _ _ _ σ hinj hQ src W _ l S mark
  intro den A bits D a b₀ J m₀ B δ₀ r M₁ Hf Ha hb hr hr' hM hB hI hf ha hc' hh δ hδ
  intro Y idx letters hjet clear bound fw hsz hpN hden X hen hAX
  obtain ⟨q,hq,hcP,hinc,hpair,ht,hq₁,hq₂⟩ := hsel
  have hN : (1:ℝ) ≤ N := by exact_mod_cast NeZero.pos N
  have hX : 0 ≤ X := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hN)
  have hX' : (N:ℝ)^r₀ ≤ 2 * Real.exp X := by
    unfold X
    rw [Real.exp_nat_mul,Real.exp_log (by linarith)]
    exact le_mul_of_one_le_left (by positivity) (by norm_num)
  have hp : N^2 ≤ Fintype.card (CurveBoxBlock M → Fin 2 → ZMod N) := by
    rw [Fintype.card_fun,Fintype.card_fun,Fintype.card_fin,ZMod.card]
    exact Nat.le_self_pow (by simp [CurveBoxBlock]) _
  refine hj (P := P) h σ hinj hQ S mark den A bits D a b₀ J m₀ hb hr hr' hM hB hI hf ha hc' hh
    δ hδ letters hjet clear bound fw hsz hpN c q hq ?_ (by simpa using hcT) hcM ?_ ?_ ?_
    hden X hq₁ hq₂ hX' hen hX hAX
  · rw [hsz]; exact hcP
  · rw [hsz]; exact hinc
  · rw [hsz]; exact hpair.trans_le hp
  · rw [hsz,Fintype.card_fun,Fintype.card_fin,ZMod.card]
    exact ht _ hplaces

#print axioms curveVariableChosen
end Q484.JointCrystal
