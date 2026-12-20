import Q484.Katz.Entry77GridReadoutPriceData
import Q484.JointCrystal.ManyPairArchFamily
import Q484.JointCrystal.ManyPairFiniteRow
namespace Q484.Katz
open Q484.Height Q484.HeightFull Q484.Height.MarkedProjection Q484.Height.SigmaPeriods
open NumberField WeierstrassCurve.Affine Finset Q484.JointCrystal Q484.Local
open Q484.Geometry Q484.AddSection Q484.AddGraph Q484.AddChange Q484.Projection.ProjectiveChart
open AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 3600000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 100000

theorem entry77GridArchSingle {K : Type} [Field K] [NumberField K]
    (M : ManyNodeVectorModel K) (g₂ g₃ : K) (deg : M.E.degree = 1)
    (family : ∀ σ : K →ₐ[ℚ] ℂ, letI := σ.toRingHom.toAlgebra;
      MarkedArchClassical M.E M.e M.s M.c g₂) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (F : Type) [Field F] [NumberField F] [Algebra K F] [DecidableEq F]
    (N : ℕ) [NeZero N],
    let W := markedShort g₂ g₃
    ∀ (β : killedBy N (M.A.pointsOver F) ≃+ ZMod N × ZMod N)
    (φ : M.A.pointsOver F →+ Point (W.baseChange F)), Function.Injective φ →
    (∀ z x y h, φ z = .some x y h →
      ∃ hy : z.toMul.left (⊥ : PrimeSpectrum F) ∈ M.e ⁻¹ᵁ U K 2, pivotRatios M.e 2 z hy = ![x,y,1]) →
    ∀ (ψ : F →+* ℂ) (u : killedBy N (M.A.pointsOver F)), φ u.val ≠ 0 →
    ‖ψ (M.value (M.pure β u.val))‖ ≤ Real.exp (A*(1+Real.log N)) ∧
    ‖ψ (gridAffineX W (φ u.val))‖ ≤ Real.exp (A*(1+Real.log N)) ∧
    ‖ψ (gridAffineY W (φ u.val))‖ ≤ Real.exp (A*(1+Real.log N)) := by
  let D := fun σ : K →ₐ[ℚ] ℂ => letI := σ.toRingHom.toAlgebra; M.archSource (family σ)
  choose C L _ _ run using fun σ => manyPairArchPure (D σ) M
  obtain ⟨H,hH⟩ := (Set.finite_range (fun σ => max (C σ) (L σ))).bddAbove
  have pos : 0 ≤ max 0 H := le_max_left _ _
  obtain ⟨D₀,hD,bound⟩ := markedArchCurvePhysical (I:=Unit) (K:=fun _ => Empty)
    g₂ g₃ (fun _ j => j.elim) (fun _ j => j.elim)
  obtain ⟨A,ha,scale⟩ := curveSampleArchScale _ _ 1 D₀ pos pos le_rfl hD
  refine ⟨A,ha,?_⟩
  intro F _ _ _ dec N _ W β φ inj compat ψ u hu
  cases Subsingleton.elim dec (Classical.typeDecidableEq F)
  let σ := (ψ.comp (algebraMap K F)).toRatAlgHom
  letI : Algebra K ℂ := σ.toRingHom.toAlgebra
  let τ : F →ₐ[K] ℂ := { ψ with commutes' := fun _ => rfl }
  have emb := M.archEmbed (family σ) g₃ φ inj compat deg τ
  have ne : u.val ≠ 0 := fun eq => hu (by rw [eq,map_zero])
  have res := run σ emb β u ne
  have upper : max (C σ) (L σ) ≤ max 0 H :=
    (hH (Set.mem_range_self σ)).trans (le_max_right _ _)
  obtain ⟨hc,hl⟩ := max_le_iff.mp upper
  obtain ⟨r,hr,ha',hx',hb',_⟩ := scale N (NeZero.pos N)
  have hx : ‖ψ (markedX (φ u.val))‖ ≤ max 0 H * N^2 :=
    res.1.trans (mul_le_mul_of_nonneg_right hc (by positivity))
  have hb : ‖ψ (M.value (M.pure β u.val))‖ ≤ max 0 H * N :=
    res.2.trans (mul_le_mul_of_nonneg_right hl (by positivity))
  have out := bound F r hr ψ 0 N (fun _ => φ u.val)
    (fun _ k => k.elim) (fun _ => 0) (fun _ k => k.elim)
    (fun _ => ⟨hu,fun k => k.elim⟩) (fun _ k => k.elim)
    (fun _ k => k.elim) (fun _ k => k.elim) (fun _ => hx.trans hx')
    (fun _ k => k.elim) (fun _ k => k.elim)
  exact ⟨hb.trans hb',(out _ (.inl ⟨(),rfl⟩)).trans (Real.exp_le_exp.mpr ha'),
    (out _ (.inr (.inl ⟨(),rfl⟩))).trans (Real.exp_le_exp.mpr ha')⟩
#print axioms entry77GridArchSingle
end Q484.Katz
