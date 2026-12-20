import Q484.SingleCrystal.ChainVariableOther
import Q484.SingleCrystal.ChainProjectionTest
import Q484.SingleCrystal.ChainVariableInput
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
set_option maxHeartbeats 830000
set_option maxRecDepth 8192

variable {K I ρ : Type} [Field K] [NumberField K] {A : AbelianVariety K}
    (E : VectorExtension A) (e : A.variety.left ⟶ space I K)
    [IsClosedImmersion e] (he : e ≫ projection I K = A.variety.hom)
    (i : I) {x₀ : fieldSource K ⟶ E.total} [Fintype ρ]
    (C : RegularChart E.total x₀ ρ)
    (hU : C.U = E.projection.left ⁻¹ᵁ (e ⁻¹ᵁ U K i))

theorem curveVariableProjection {M J : Type} [Fintype M] [DecidableEq M] {N d : ℕ} [NeZero N]
    (h : Fin d ≃ Col M J) (test : M → FullGrid (Fin 2) N → Prop) (q : ℕ)
    (hb : ∀ a x, (univ.filter fun y => ¬test a (x + gridTorsionEmbed (Fin 2) N y)).card *
      (q * Fintype.card M) ≤ Fintype.card (Option (Fin 2) → Fin 2 → ZMod N)) (x : Fin d → ZMod N) :
    (univ.filter fun v => ¬∀ a, test a (curveMarkedSource h a (x + curveSampleEmbed h v))).card * q ≤
      Fintype.card (CurveBoxBlock M → Fin 2 → ZMod N) := by
  by_cases hq : 0 < q * Fintype.card M
  · let D := Fintype.card (CurveBoxBlock M → Fin 2 → ZMod N)
    have bad := curveVariableBad (c := D / (q * Fintype.card M))
      (fun (a : M) v => test a (curveMarkedSource h a (x + curveSampleEmbed h v)))
      (fun a => (Nat.le_div_iff_mul_le hq).mpr (curveProjection_test h a (test a) _ (hb a) x))
    refine (Nat.mul_le_mul_right q bad).trans ?_
    rw [mul_comm (Fintype.card M),mul_assoc,mul_comm (Fintype.card M)]
    exact Nat.div_mul_le_self _ _
  · rcases Nat.mul_eq_zero.mp (Nat.eq_zero_of_not_pos hq) with hq|hm
    · simp [hq]
    · letI := Fintype.card_eq_zero_iff.mp hm
      simp

include he hU in
theorem curveVariableLocal [Fintype I] {L : Type} [Field L] [CharZero L]
    [IsAlgClosed L] [Algebra K L] (count : powerTorsionSource K L)
    {M : Type} [Fintype M] [DecidableEq M] [Nonempty M] (pt : M → E.points) (hn : Nonempty (e ⁻¹ᵁ U K i))
    (hdim : Module.finrank K (lieSpace A.variety A.origin) = 1)
    (hggk : GGKComparison (K := K) A) :
    ∃ (cap : ℕ) (H₀ G : ℝ), 0 ≤ H₀ ∧ 0 ≤ G ∧
    ∀ {F P : Type} [Field F] [NumberField F] [Algebra K F] [Fintype P] [DecidableEq P] [Nonempty P]
      {N d : ℕ} [NeZero N] {J₀ : Type}
    (h : Fin d ≃ Col M J₀)
    (σ : F →ₐ[K] L) (Q : M → fieldRows E.total F)
    (label : (Fin 2 → ZMod N) →+ fieldRows E.total F),
    Function.Injective label → (∀ a, N • Q a = restrictPoints E.total (fieldPointArrow K F) (pt a)) →
    let src := curveMarkedSource (N := N) h
    let T := CurveBoxBlock M
    let A₀ := Fin 2 → ZMod N
    let embed := curveSampleEmbed (N := N) h
    ∀ {W : Type} [Fintype W] {l : ℕ} (S : Finset (Fin l → ℕ)) (mark : W → M)
    (den : M → FullGrid (Fin 2) N → Ideal (𝓞 F))
    (A : M → FullGrid (Fin 2) N → InfinitePlace F → ℝ) (bits D a b₀ J m₀ : ℕ)
    {B δ₀ r M₁ Hf Ha : ℝ} (hb : 0 < b₀) (hr : 0 < r) (hr' : r ≤ 1)
    (hM : 1 ≤ M₁) (hB : 0 ≤ B) (hI : ∀ u x, den u x ≠ ⊥)
    (hf : ∀ u x, normalizedLogNorm (den u x) ≤ Hf)
    (ha : ∀ u x v, 0 ≤ A u x v) (hc : ∀ u x, coefficientCost ∅ (fun _ => 0) (A u x) ≤ Ha)
    (hh : ∀ u x (v : InfinitePlace F), rowHeight C (Q u) label x v.embedding ≤ 2 * Real.exp (A u x v))
    (δ : W → ℂ) (hδ : ∀ w, ‖δ w‖ ≤ δ₀),
    let Y := ↥S × Multiplicative (Fin d → ZMod N)
    let idx : Y ≃ (Fin d → ZMod N) × ↥S := (Equiv.prodComm _ _).trans
      (Equiv.prodCongr Multiplicative.toAdd (Equiv.refl _))
    ∀ (letters : W → Matrix Y Y F),
    (∀ w, ∃ coeff, letters w = shiftedJet S idx 1 coeff) →
    (∀ w y z, IdealClears (letterIdeal (den (mark w) (src (mark w) (idx y).1)) bits D a b₀ J) (letters w y z)) →
    (∀ w (ψ : F →+* ℂ) y z, ‖ψ (letters w y z)‖ ≤
        (((D : ℝ) + 1) ^ Fintype.card (Unit ⊕ (Option (Fin 2) × ρ)) *
          (B * Real.exp ‖δ w‖ + 2 / (2 : ℝ)^bits)) *
        ((rowHeight C (Q (mark w)) label (src (mark w) (idx y).1) ψ * 2 ^ 2)^D /
          rowGridRadius C (Q (mark w)) label (src (mark w) (idx y).1) ψ r M₁ m₀ ^ J)) →
      ∀ (fw : complexBallApproximation F) (R : ℝ) (hsz : Fintype.card P = ⌈R^31⌉₊^2)
      (p : ℕ) [Fact p.Prime] (place : Ideal (𝓞 K)) [place.IsMaximal]
      [place.LiesOver (Ideal.span {(p : ℤ)})] (hn : ¬p ∣ N) (c q : ℕ),
    let recv := receivingPlaces F place
    0 < q → c ≤ Fintype.card P → Fintype.card T*1 ≤ c → Fintype.card M * 3 ≤ c →
    3*((Fintype.card P).choose (1+1)*(Fintype.card T*cap)) < N^2 →
    3*(Fintype.card P * Fintype.card P) < Fintype.card (T → A₀) →
    3*(((recv.card+Fintype.card (InfinitePlace F))*Fintype.card (Fin d → ZMod N))*(Fintype.card P).choose c) < q^c →
    (∀ u x, maximalRow C (Q u) label x (den u x)) →
    ∀ (e : ℕ) (X : ℝ), (e:ℝ)*Real.log p ≤ Hf → 0 ≤ X → X ≤ Ha →
    Fintype.card M * (H₀*(1+Real.log N)+3*((Fintype.card P).choose 2:ℝ)*G) ≤ Hf - Real.log N →
    ∀ (accept : M → ↥recv → FullGrid (Fin 2) N → Prop) (arch : M → InfinitePlace F → FullGrid (Fin 2) N → Prop),
    (∀ a v x, (univ.filter fun y => ¬accept a v (x + gridTorsionEmbed (Fin 2) N y)).card*(q*Fintype.card M) ≤
      Fintype.card (Option (Fin 2) → Fin 2 → ZMod N)) →
    (∀ a v x, (univ.filter fun y => ¬arch a v (x + gridTorsionEmbed (Fin 2) N y)).card*(q*Fintype.card M) ≤
      Fintype.card (Option (Fin 2) → Fin 2 → ZMod N)) →
    (∀ a v i, arch a v i → rowHeight C (Q a) label i v.embedding ≤ 2*Real.exp X) →
      (∀ a (v : ↥recv) i, accept a v i → ∀ (h : chartKeep C (Q a) label i) j t,
        ‖algebraMap F (receiveField F p place ((receivingIndex F place).symm v))
          (sectionValue C.U (C.coord t) (gridBlock (Q a) label i j).toMul.left (h j))‖ ≤ (p:ℝ)^e) →
    let k := Fintype.card (Unit ⊕ (Option (Fin 2) × ρ))
    let H := letterCost bits D a b₀ J 2 k m₀ B δ₀ r M₁ Hf Ha
    let aMax := (letterArchCost D J bits 2 k m₀ B δ₀ r M₁ + ((D:ℝ)+J*m₀)*X)/Real.log 2
    ∀ (B₀ m exponent : ℕ), 0 ≤ H → ballThreshold F + Fintype.card P * (Fintype.card M * H) ≤ B₀ * Real.log 2 →
    aMax ≤ m*R^(exponent+72) → (B₀:ℝ) ≤ m*R^(exponent+72) → Fintype.card M * (2*H/Real.log 2) ≤ m*R^(exponent+72) →
    Nonempty (CurveShiftInput m exponent c R letters) := by
  obtain ⟨cap,H₀,G,hH,hG,run⟩ := curveVariableOtherShiftData E e he i C hU count pt hn hdim hggk
  refine ⟨cap,H₀,G,hH,hG,?_⟩
  intro F P _ _ _ _ _ _ N d _ J₀ h σ Q label hinj hQ src T A₀ embed W _ l S mark
  intro den A bits D a b₀ J m₀ B δ₀ r M₁ Hf Ha hb hr hr' hM hB hI hf ha hc hh δ hδ
  intro Y idx letters hjet clear bound fw R hsz p _ place _ _ hpN c q recv hq hc₀ hcg hmc hi hp ht
  intro hden en X hen hX hAX hcost accept arch hacc hw hheight hrecv
  obtain ⟨loci,hloci,other,hbad,hweight⟩ := run (P := P) h σ Q label hinj hQ recv
  let acc := fun v y => ∀ a, accept a v (src a y)
  refine curveVariableInput C Q label S mark src den A bits D a b₀ J m₀ hb hr hr' hM hB hI hf ha hc hh
    δ hδ letters hjet clear bound fw R hsz 1 cap (by decide) (by simp [A₀,ZMod.card]) embed
    loci hloci p place hpN c q hq hc₀ hcg hi hp ht acc (fun v y => ∀ a, arch a v (src a y))
    (receivingPredicate recv acc other) (fun v => by simpa only [acc,src,embed,T,A₀] using curveVariableProjection h (fun a => accept a v) q (fun a => hacc a v))
    (fun v => by simpa only [src,embed,T,A₀] using curveVariableProjection h (fun a => arch a v) q (fun a => hw a v)) ?_ hden en X hen hX hAX
    (fun v y hy a => hheight a v (src a y) (hy a)) ?_
  · intro f hf' _
    refine ⟨fun v y => (receivingPredicate_recv recv acc other f v y).mpr,?_⟩
    intro v hv y
    simpa only [receivingPredicate_other recv acc other f v hv] using (hbad f hf' v hv y).trans hmc
  · intro f hf' _
    obtain ⟨w,hw₀,hw₁,hval⟩ := hweight f hf'
    exact ⟨fun v y hy a => hrecv a v (src a y) ((receivingPredicate_recv recv acc other f v y).mp hy a),
      w,hw₀,fun s => (hw₁ s).trans hcost,
      fun v hv y hy => hval v hv y ((receivingPredicate_other recv acc other f v hv y).mp hy)⟩

#print axioms curveVariableLocal
end Q484.JointCrystal
