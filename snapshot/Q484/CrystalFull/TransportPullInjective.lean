import Q484.CrystalFull.TransportGenericSquare
import Mathlib.RingTheory.Kaehler.JacobiZariski
import Mathlib.RingTheory.Smooth.Field
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic

namespace Q484.CrystalFull
open Q484.Crystal KaehlerDifferential TensorProduct

theorem transportPullInjective {k A B : Type*} [Field k] [Field A] [Field B]
    [Algebra k A] [Algebra k B] [CharZero k] (f : A →ₐ[k] B) :
    Function.Injective (pdPull f) := by
  letI := f.toRingHom.toAlgebra
  letI : IsScalarTower k A B := IsScalarTower.of_algebraMap_eq fun a => (f.commutes a).symm
  letI : CharZero A := charZero_of_injective_algebraMap (algebraMap k A).injective
  haveI : Algebra.FormallySmooth A B := by
    obtain ⟨s,hs⟩ := exists_isTranscendenceBasis A B
    haveI := IntermediateField.isAlgebraic_adjoin_iff_top.mpr hs.isAlgebraic
    exact Algebra.FormallySmooth.of_algebraicIndependent_of_isSeparable hs.1
  haveI : Subsingleton (Algebra.H1Cotangent A B) := by infer_instance
  apply (injective_iff_map_eq_zero _).mpr
  intro w hw
  have hm : KaehlerDifferential.map k k A B w = 0 := (transport_pd_tower w).symm.trans hw
  have hz : mapBaseChange k A B ((1 : B) ⊗ₜ[A] w) = 0 := by
    rw [mapBaseChange_tmul,hm,smul_zero]
  obtain ⟨z,he⟩ := (Algebra.H1Cotangent.exact_δ_mapBaseChange k A B _).mp hz
  rw [Subsingleton.elim z 0,map_zero] at he
  apply (Module.FaithfullyFlat.one_tmul_eq_zero_iff (A := B) (R := A) (M := KaehlerDifferential k A) (m := w)).mp
  exact he.symm

#print axioms transportPullInjective
end Q484.CrystalFull
