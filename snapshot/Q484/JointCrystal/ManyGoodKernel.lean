import Q484.JointCrystal.ManyFullWindow
import Q484.CrystalFull.ManyNonCM

namespace Q484.JointCrystal
open Q484.CrystalFull Q484.Height Q484.General Q484.Criterion
open Q484.Main Q484.Scales Q484.Stopping Q484.Upper Filter
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : Type} [Field K] [NumberField K]
  {Ω : Type} [Field Ω] [Algebra K Ω] [DecidableEq Ω] [Algebra Ω ℂ] [Normal K Ω]
  {E : Option ι → WeierstrassCurve.Affine K} {betti : ∀ i, CurveBetti (E i) Ω}
  {L : Type} [Field L] [CharZero L] {B : ι → Frame L} {A : Frame ℂ} {U : ι → Frame ℂ}

attribute [local instance] primeFact
variable [Algebra.IsIntegral K Ω] [CompactSpace (Ω ≃ₐ[K] Ω)]

theorem ManyFullWindowInput.openImage (data : ManyFullWindowInput betti B A U)
    (hf : A.det ≠ 0) (he : ∀ i, A.det = (U i).det) (hb : ∀ i, (B i).det = 1)
    (hd : ∀ g p i j, ((betti i).tate g p).val.det = ((betti j).tate g p).val.det)
    (image : (fullFamilyTate betti hd).range.FiniteIndex ∨
      ((familyTate betti (fun g p i j => hd g p (some i) (some j))).range.FiniteIndex ∧
       ∃ T : ∀ p : Nat.Primes, Frame ℚ_[p.val],
       (∀ (p : Nat.Primes) (t : ℚ_[p.val]), T p ≠ t • (1 : Frame ℚ_[p.val])) ∧
       (∀ p g, T p * (algebraMap ℤ_[p.val] ℚ_[p.val]).mapMatrix ((betti none).tate g p).val =
         (algebraMap ℤ_[p.val] ℚ_[p.val]).mapMatrix ((betti none).tate g p).val * T p)))
    (M : Type) [Field M] [CharZero M] [Algebra M L] [Algebra.IsAlgebraic ℚ M] [IsScalarTower ℚ M L] :
    AlgebraicIndependent M (freeEntries Empty.elim B) ∧
    ∀ p : MvPolynomial (Slots ι) M,
      MvPolynomial.aeval (entries B) p = 0 ↔ p ∈ Ideal.span (Set.range (manyDet (σ:=ι) M)) := by
  have good : ∀ᶠ l in cofinite, GoodPlace betti l := by
    rcases image with h | ⟨h,T,hn,hc⟩
    · exact many_good_places_nonCM betti hd h
    · exact many_good_places betti (fun g p i j => hd g p (some i) (some j)) h T hn hc
  exact ⟨manyNode_independent M B (data.test good hf he hb), data.kernel good hf he hb M⟩

#print axioms ManyFullWindowInput.openImage

end Q484.JointCrystal

