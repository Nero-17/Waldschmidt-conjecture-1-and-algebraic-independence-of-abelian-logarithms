import Q484.HeightFull.RankStopSectionSingle
import Q484.SignedFull.DirectPsiTowerCoordMatch
import Q484.SignedFull.DirectPsiRawWindowVector
namespace Q484.Height
open Q484.HeightGrid Q484.Local Q484.Smooth Q484.AddChange Q484.Mixed Q484.Division
open scoped Classical
open Q484.Crystal Q484.Signed.Direct Q484.Readout
open Q484.Height.MarkedProjection Q484.CrystalFull
open Q484.Height.ComplexFactor Q484.JointCrystal Q484.Upper Q484.Height.SigmaPeriods
open WeierstrassCurve.Affine
open Q484.Geometry CategoryTheory AlgebraicGeometry Q484.MovingCompare
open scoped CategoryTheory.MonObj
attribute [local instance] sectionAlgebra
set_option maxRecDepth 14000
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
set_option backward.isDefEq.respectTransparency true
open Q484.Projection.ProjectiveChart Q484.HeightFull Q484.Main Q484.FourierCut

variable {I K F : Type} [LinearOrder I] [Field K] [NumberField K] [Field F] [NumberField F] [Algebra K F]

theorem rankStopSectionGen [Fintype I] {d N : ℕ} [NeZero N]
    [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
    (ix : Fin d ≃ Col I (PairIndex I)) {E : Type} [AddCommGroup E]
    [DecidableEq F] [Algebra K ℂ] [Algebra F ℂ] (M : ManyNodeVectorModel K)
    (W : WeierstrassCurve.Affine K)
    (φ : M.A.pointsOver F →+ Point (W.baseChange F)) (inj : Function.Injective φ)
    (compat : ∀ z x y h, φ z = .some x y h →
      ∃ hy : z.toMul.left (⊥ : PrimeSpectrum F) ∈ M.e ⁻¹ᵁ U K 2, pivotRatios M.e 2 z hy = ![x,y,1])
    (a' b' : K) (image : Set.range M.e = ↑(vectorCubicSet a' b'))
    (pv : E →+ (I → M.E.ambientPoints F))
    (P₀ Q : E) (hQ : N • Q = P₀) (basis : killedBy N E ≃+ TorsionCoords I N)
    (β : killedBy N (M.A.pointsOver F) ≃+ ZMod N × ZMod N)
    (root : ZMod N → F) :
    let vec := ManyNodeVectorModel.vector M M β β pv
    let gen := fun y : Fin d → ZMod N => chosenGeneratorPoint ix (chosenTowerLabel M.E M.e β)
      (chosenTowerCoord M.E M.e M.s M.c M.k) root (Multiplicative.ofAdd y)
    (∀ y, gen y (.inl ()) = ((y (ix.symm .scalar)).val:F)/(N:ℕ)) ∧
    (∀ y l t, gen y (.inr (.inl (.inr (.inl l),t))) =
      manyNodeDoubleRows P₀ Q hQ basis β β ix (fun r z a b =>
        ![vec r z a b (.inr (true,l)),gridAffineX W (φ (b l)),gridAffineY W (φ (b l))] t) y) ∧
    (∀ y l t, gen y (.inr (.inl (.inr (.inr l),t))) =
      manyNodeDoubleRows P₀ Q hQ basis β β ix (fun r z a b =>
        ![vec r z a b (.inr (false,l)),gridAffineX W (φ (a l)),gridAffineY W (φ (a l))] t) y) := by
  intro vec gen
  have hm : ∀ y, gen y = chosenManyGeneratorPoint ix (rawWindowBasis M M β β)
      (rawWindowCoord M M β β W W φ φ) root (Multiplicative.ofAdd y) :=
    fun y => psiTowerPointMatch M β W φ inj compat a' b' image ix root (Multiplicative.ofAdd y)
  obtain ⟨hx,h₁,h₀⟩ := rawWindowVectorMatch M M β β W W φ φ P₀ Q hQ basis ix pv root
  exact ⟨fun y => (congrFun (hm y) _).trans (hx y),
    fun y l t => (congrFun (hm y) _).trans (h₁ y l t),
    fun y l t => (congrFun (hm y) _).trans (h₀ y l t)⟩

theorem rankStopSectionGenCast (D : WeierstrassCurve.Affine ℤ)
    (P : I → (D.map (Int.castRingHom ℚ)).Point) (m : ℕ) :
    let pts := fun i => m • P i
    let Wbase : WeierstrassCurve ℚ := D.map (Int.castRingHom ℚ)
    let g₂ := algebraMap ℚ K ((D.c₄ : ℚ)/12)
    let t := algebraMap ℚ K ∘ rankStopSectionY D pts
    let c₀ := algebraMap ℚ K ∘ rankStopSectionZ D pts
    algebraMap K F g₂ = algebraMap ℚ F (Wbase.c₄/12) ∧
    algebraMap K F ∘ t = algebraMap ℚ F ∘ rankStopSectionY D pts ∧
    algebraMap K F ∘ c₀ = algebraMap ℚ F ∘ rankStopSectionZ D pts := by
  intro pts Wbase g₂ t c₀
  have e : (algebraMap K F).comp (algebraMap ℚ K) = algebraMap ℚ F := Subsingleton.elim _ _
  exact ⟨(rankStopSectionG₂ (K:=K) (F:=F) D).symm,
    funext fun _ => DFunLike.congr_fun e _,funext fun _ => DFunLike.congr_fun e _⟩

#print axioms rankStopSectionGen
#print axioms rankStopSectionGenCast
end Q484.Height
