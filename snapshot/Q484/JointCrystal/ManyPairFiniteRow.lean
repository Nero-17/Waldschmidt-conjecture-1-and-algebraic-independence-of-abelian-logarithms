import Q484.JointCrystal.ManyPairFiniteX
import Q484.JointCrystal.ManyPairVectorFamily
import Q484.SingleCrystal.ChainVectorAway
namespace Q484.JointCrystal
open NumberField CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open Q484.HeightFull Q484.Division IsDedekindDomain
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 4300000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
open Q484.Height.SigmaPeriods Q484.Height Q484.Crystal WeierstrassCurve.Affine Real
variable {K : Type} [Field K] [NumberField K]

theorem manyPairFiniteRow (M : ManyNodeVectorModel K) (g₂ g₃ : K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (F : Type) [Field F] [NumberField F] [Algebra K F] [DecidableEq F]
      (N : ℕ) [NeZero N],
    let W := markedShort g₂ g₃
    ∀ [he : (W.baseChange F).IsElliptic],
    ∃ g : FinitePlace F → ℝ, (∀ v, 0 ≤ g v) ∧
      (∀ s, coefficientCost s g (fun _ => 0) ≤ C*(1+log N)) ∧
      ∀ (β : killedBy N (M.A.pointsOver F) ≃+ ZMod N × ZMod N)
        (φ : M.A.pointsOver F →+ Point (W.baseChange F)), Function.Injective φ →
        (∀ z x y h, φ z = .some x y h →
          ∃ hy : z.toMul.left (⊥ : PrimeSpectrum F) ∈ M.e ⁻¹ᵁ U K 2, pivotRatios M.e 2 z hy = ![x,y,1]) →
        ∀ (v : FinitePlace F) (u : killedBy N (M.A.pointsOver F)), φ u.val ≠ 0 →
        v (M.value (M.pure β u.val)) ≤ exp (g v) ∧
        v (gridAffineX W (φ u.val)) ≤ exp (g v) ∧ v (gridAffineY W (φ u.val)) ≤ exp (g v) := by
  obtain ⟨m,hm,f⟩ := manyPairFiniteX g₂ g₃
  obtain ⟨l,hl,a⟩ := markedPhysicalCurveFinite (K:=fun _ : Unit => Empty) g₂ g₃
    (fun _ j => Empty.elim j) (fun _ j => Empty.elim j)
  obtain ⟨B,hB,b⟩ := manyNodeVectorAway M.E M.e M.he M.s M.hs M.k (fun _ : Unit => 0) M.coeff M.model M.c
  have hm' := log_nonneg (show (1:ℝ) ≤ m by exact_mod_cast hm)
  have hl' := log_nonneg (show (1:ℝ) ≤ l by exact_mod_cast hl)
  refine ⟨4*(log l + 2*log m + 2) + B*(1+log m),by positivity,?_⟩
  intro F _ _ _ dec
  cases Subsingleton.elim dec (Classical.typeDecidableEq F)
  intro N _ W he
  obtain ⟨hr,cr,_⟩ := markedFiniteRadius F m N hm (NeZero.pos N)
  obtain ⟨g,hg,cg,bg⟩ := a F _ _ hr cr
  obtain ⟨t,ht,ct,bt⟩ := b F m N hm
  refine ⟨fun v => g v + t v,fun v => add_nonneg (hg v) (ht v),?_,?_⟩
  · intro s
    rw [markedFiniteAdd]
    refine (add_le_add (cg s) (ct s)).trans ?_
    rw [Nat.cast_mul,Real.log_mul (by positivity) (Nat.cast_ne_zero.mpr (NeZero.ne N))]
    have hn := log_nonneg (show (1:ℝ) ≤ N by exact_mod_cast NeZero.pos N)
    nlinarith only [mul_nonneg hl' hn,mul_nonneg hm' hn,mul_nonneg (mul_nonneg hB hm') hn]
  intro β φ inj compat v u nz
  have hu : u.val ≠ 0 := fun e => nz (by rw [e,map_zero])
  have hx := f F N v (φ u.val) nz
    ((map_nsmul φ N u.val).symm.trans ((congrArg φ u.property).trans (map_zero φ)))
  have eq : gridAffineX W (φ u.val) = markedX (φ u.val) := by cases φ u.val <;> rfl
  have read := M.reads_pure W φ inj compat (0 : ZMod N) β u hu
  have hvec := bt v 0 () _ _ read (by rw [eq]; exact hx)
  have hout := bg v 0 N (fun _ => φ u.val) (fun _ j => Empty.elim j) (fun _ => 0)
    (fun _ j => Empty.elim j) (fun _ => ⟨nz,fun j => Empty.elim j⟩)
    (fun _ j => Empty.elim j) (fun _ j => Empty.elim j) (fun _ j => Empty.elim j)
    (fun _ => hx) (fun _ j => Empty.elim j) (fun _ j => Empty.elim j)
  exact ⟨hvec.trans (exp_le_exp.mpr (le_add_of_nonneg_left (hg v))),
    (hout _ (.inl ⟨(),rfl⟩)).trans (exp_le_exp.mpr (le_add_of_nonneg_right (ht v))),
    (hout _ (.inr (.inl ⟨(),rfl⟩))).trans (exp_le_exp.mpr (le_add_of_nonneg_right (ht v)))⟩
#print axioms manyPairFiniteRow
end Q484.JointCrystal
