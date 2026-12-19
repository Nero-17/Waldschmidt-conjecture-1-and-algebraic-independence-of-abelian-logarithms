import Q484.JointCrystal.ManyNodeFrameDoubleGrid
import Q484.HeightFull.GridVectorDivision
import Q484.HeightFull.GridPeriodLog
namespace Q484.JointCrystal
open Q484.Height Q484.Height.MarkedProjection WeierstrassCurve.Affine
open Q484.Height.ComplexFactor Q484.Crystal
open scoped Classical
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000
variable {I E A₀ A₁ F K : Type} [LinearOrder I] [AddCommGroup E] [AddCommGroup A₀] [AddCommGroup A₁]
    [Field K] [Field F] [Algebra K F] [DecidableEq F] [Algebra F ℂ] {N : ℕ} [NeZero N]
    {d : ℕ}
local notation "Lab" => Labels (upperMarks (I := I))
local notation "Idx" => (I ⊕ (Bool × Fin 2))
theorem chainDoubleRowsBase
    (W₀ W₁ : WeierstrassCurve.Affine K)
    (base : E → I → A₁) (mark : ∀ i, upperMarks i → A₁)
    (φ₀ : A₀ → Point (W₀.baseChange F)) (φ₁ : A₁ → Point (W₁.baseChange F))
    (vec : ZMod N → E → (Fin 2 → A₀) → (Fin 2 → A₁) → Idx → F)
    (r : ZMod N) (z : E) (a : Fin 2 → A₀) (b : Fin 2 → A₁)
    (h₀ : ∀ x, x ≠ 0 → φ₀ x ≠ 0) (h₁ : ∀ x, x ≠ 0 → φ₁ x ≠ 0)
    (good : manyNodeDoubleGood base mark r z a b)
    (charts : Idx → EllipticChart Lab) (A : FrameForms Lab d) (p : Fin d → ℂ)
    (u : ∀ i, ℂ →+ Point (((doubleGridCurve W₀ W₁ i).baseChange F).baseChange ℂ))
    (point : ∀ i, u i (A.z i p) = complexPointEmbedding (doubleGridCurve W₀ W₁ i) F
       (doubleGridQ W₀ W₁ base φ₀ φ₁ z a b i))
    {T : Idx → Type*} [∀ i, AddCommGroup (T i)]
    (expV : ∀ i, (ℂ × ℂ) →+ T i)
    (sectionV : ∀ i, Point (((doubleGridCurve W₀ W₁ i).baseChange F).baseChange ℂ) → T i)
    (inc : ∀ i, ℂ →+ T i)
    (vertical : ∀ i c, expV i (0,c) = 0 → c = 0)
    (chart : ∀ i x y, u i x ≠ 0 → expV i (x,y + (charts i).ζ x) = sectionV i (u i x) + inc i y)
    (Λ η : Idx → ℤ × ℤ →+ ℂ)
    (period : ∀ i v, expV i (Λ i v,η i v) = 0)
    (lift : Idx → ℤ × ℤ) (β : I → Fin 2 → ℂ)
    (hz : ∀ i, (N:ℂ) * A.z i p = gridPeriodCount I r.val i * pureExtend β i 0 + Λ i (lift i))
    (ht : ∀ i, (N:ℂ) * A.t i p = gridPeriodCount I r.val i * pureExtend β i 1 + η i (lift i))
    (division : ∀ i, N • (sectionV i (complexPointEmbedding (doubleGridCurve W₀ W₁ i) F
      (doubleGridQ W₀ W₁ base φ₀ φ₁ z a b i)) + inc i (algebraMap F ℂ (vec r z a b i))) =
      gridPeriodCount I r.val i • expV i (pureExtend β i 0,pureExtend β i 1)) :
    ∀ i, algebraMap F ℂ (vec r z a b i) = A.t i p - (charts i).ζ (A.z i p) := by
  intro i
  have nq : doubleGridQ W₀ W₁ base φ₀ φ₁ z a b i ≠ 0 := by
    rcases i with i | ⟨_|_,j⟩
    · exact h₁ _ (good.1 i).1
    · exact h₀ _ (good.2.1 j)
    · exact h₁ _ (good.2.2 j)
  have nu : u i (A.z i p) ≠ 0 := by
    rw [point,ne_eq,map_eq_zero_iff _ (complexPointEmbedding_injective _ _)]
    exact nq
  have he : N • (A.z i p,A.t i p) =
      gridPeriodCount I r.val i • (pureExtend β i 0,pureExtend β i 1) + (Λ i (lift i),η i (lift i)) := by
    ext <;> simp [nsmul_eq_mul,hz i,ht i]
  have hv : N • expV i (A.z i p,A.t i p) =
      gridPeriodCount I r.val i • expV i (pureExtend β i 0,pureExtend β i 1) := by
    rw [← map_nsmul,he,map_add,period,add_zero,map_nsmul]
  let y := algebraMap F ℂ (vec r z a b i)
  have hd : N • ((A.z i p,y + (charts i).ζ (A.z i p)) - (A.z i p,A.t i p)) =
      (0,(N:ℂ) * (y + (charts i).ζ (A.z i p) - A.t i p)) := by
    ext <;> simp [nsmul_eq_mul]
  have h := vertical i ((N:ℂ) * (y + (charts i).ζ (A.z i p) - A.t i p)) (by
    rw [← hd,map_nsmul,map_sub,chart i _ _ nu,point i,smul_sub,hv]
    exact sub_eq_zero.mpr (division i))
  exact eq_sub_iff_add_eq.mpr (sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left
    (Nat.cast_ne_zero.mpr (NeZero.ne N))))
#print axioms chainDoubleRowsBase
end Q484.JointCrystal
