import Q484.Local.SinglePowerCount
import JAB12N9A2
open CategoryTheory AlgebraicGeometry Finset
open Q484.Geometry Q484.Division Q484.Readout Q484.Local
open scoped CategoryTheory.MonObj Classical Fin.CommRing
namespace Q484.Main
open Q484.Projection.ProjectiveChart Q484.Projection
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

theorem projectedClosedTorsionD19 {K L : Type} [Field K] [NumberField K]
    [Field L] [CharZero L] [IsAlgClosed L] [Algebra K L]
    {A : AbelianVariety K} (E : VectorExtension A)
    (count : powerTorsionSource K L)
    {I : Type} (f : A.variety.left ⟶ space I K) (i : I) (d : ℕ)
    (hdim : topologicalKrullDim {x : A.variety.left | f x ∉ U K i} ≤ d) :
    ∃ C : ℕ, ∀ (N n : ℕ) [NeZero N] (F : Type) [Field F] [NumberField F] [Algebra K F]
      (σ : F →ₐ[K] L) (label : (Fin n → ZMod N) →+ fieldRows E.total F),
      Function.Injective label →
      (univ.filter fun u : Fin n → ZMod N =>
        ((projectAmbient E F (label u)).toMul.left ≫ f) (⊥ : PrimeSpectrum F) ∉ U K i).card ≤
          C * N^(2*d) := by
  let Z := {x : A.variety.left | f x ∉ U K i}
  have hclosed : IsClosed Z := ((U K i).isOpen.preimage f.continuous).isClosed_compl
  obtain ⟨C,hC⟩ := (closedTorsion_of_power count A (fieldSpecMap K L) d).1 Z hclosed hdim
  refine ⟨C,?_⟩
  intro N n inst F fld nf alg σ label hi
  obtain ⟨T,hT,hcard⟩ := hC N (Nat.pos_of_ne_zero (NeZero.ne N))
  let y := fun u => receivingPoints E σ (label u)
  have ht (u : Fin n → ZMod N) : N • y u = 0 := by
    unfold y
    rw [← map_nsmul,← map_nsmul,show N • u = 0 by
      funext j
      simp [Pi.smul_apply,nsmul_eq_mul],map_zero,map_zero]
  refine le_trans (card_le_card_of_injOn
    (fun u => (projectAmbient E L (y u)).toMul) ?_ ?_) hcard
  · intro u hu
    apply hT
    · have he : N • projectAmbient E L (y u) = 0 := by
        change N • E.project (Over.mk (fieldSpecMap K L)) (y u) = 0
        rw [← map_nsmul,ht,map_zero]
      exact congrArg Additive.toMul he
    · intro h
      apply (mem_filter.mp hu).2
      change ((projectAmbient E F (label u)).toMul.left ≫ f)
          ((Spec.map (CommRingCat.ofHom σ.toRingHom)) (⊥ : PrimeSpectrum L)) ∈ U K i at h
      rw [show (Spec.map (CommRingCat.ofHom σ.toRingHom)) (⊥ : PrimeSpectrum L) =
          (⊥ : PrimeSpectrum F) from Subsingleton.elim _ _] at h
      exact h
  · intro u _ v _ h
    apply hi
    apply receivingPoints_injective E σ
    apply Q484.Mixed.vector_project_injective E (NeZero.ne N) ((ht u).trans (ht v).symm)
    exact Additive.toMul.injective h
end Q484.Main
