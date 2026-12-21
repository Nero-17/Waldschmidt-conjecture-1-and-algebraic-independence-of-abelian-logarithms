import JStage1705Chart
import Q484.Division.ReceivingBad
open CategoryTheory AlgebraicGeometry Finset
open Q484.Geometry Q484.Division Q484.Readout Q484.Local
open scoped CategoryTheory.MonObj Classical Fin.CommRing
namespace Q484.Main
open Q484.Projection.ProjectiveChart Q484.Projection
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

theorem projectedBadCardAB {K F : Type} [Field K] [NumberField K]
    [Field F] [NumberField F] [Algebra K F]
    {A : AbelianVariety K} (E : VectorExtension A) {n N : ℕ} [NeZero N]
    (label : (Fin n → ZMod N) →+ fieldRows E.total F) (hi : Function.Injective label)
    {I : Type} (f : A.variety.left ⟶ space I K) (i : I)
    (hp : ((projectAmbient E F (label 0)).toMul.left ≫ f)
      (⊥ : PrimeSpectrum F) ∈ U K i)
    (D : ℕ)
    (intersection : ∀ j : I, (∃ P : A.pointsOver F,
        (P.toMul.left ≫ f) (⊥ : PrimeSpectrum F) ∈ U K j) →
      ∃ T : Finset (A.pointsOver F), T.card ≤ D ∧
        ∀ P : A.pointsOver F, N • P = 0 →
          (P.toMul.left ≫ f) (⊥ : PrimeSpectrum F) ∉ U K j → P ∈ T) :
    (univ.filter fun u : Fin n → ZMod N =>
      ((projectAmbient E F (label u)).toMul.left ≫ f) (⊥ : PrimeSpectrum F) ∉ U K i).card ≤ D := by
  obtain ⟨T,hT,cover⟩ := intersection i ⟨projectAmbient E F (label 0),hp⟩
  have ht (u : Fin n → ZMod N) : N • label u = 0 := by
    rw [← map_nsmul,show N • u = 0 by
      funext j
      simp [Pi.smul_apply,nsmul_eq_mul],map_zero]
  refine le_trans (card_le_card_of_injOn (fun u => projectAmbient E F (label u)) ?_ ?_) hT
  · intro u hu
    apply cover _ _ (mem_filter.mp hu).2
    change N • E.project (Over.mk (fieldSpecMap K F)) (label u) = 0
    rw [← map_nsmul,ht,map_zero]
  · intro u _ v _ h
    exact hi (Q484.Mixed.vector_project_injective E (NeZero.ne N) ((ht u).trans (ht v).symm) h)
end Q484.Main
