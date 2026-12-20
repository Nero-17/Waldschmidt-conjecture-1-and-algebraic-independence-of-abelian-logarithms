import Q484.CrystalFull.TransportReferencePreimage
import Q484.CrystalFull.TransportPowerKillResidueCoeff
namespace Q484.Crystal
open IsLocalRing Q484.CrystalFull
universe u
variable {K : Type u} [NormedField K] [IsUltrametricDist K]
local notation "B" => traceTransportBall K
variable {O U V : Type u} [CommRing O] [CommRing U] [CommRing V]
  [IsLocalRing U] [IsLocalRing V]
set_option maxHeartbeats 1600000

theorem transport_preimage_norm (α : U →+* B) [IsLocalHom α]
    (k : Subfield (ResidueField B)) [Algebra O k] (β : O →+* B)
    (hb : ∀ y, k.subtype (algebraMap O k y) = residue B (β y)) :
    let ρ := (ResidueField.map α).comp (residue U)
    let R := transportPreimage ρ k
    letI : Algebra R k := (transportPreimageMap ρ k).toAlgebra
    ∀ (x : R) (y : O), algebraMap R k x = algebraMap O k y →
      ‖((α.comp R.subtype) x : K) - (β y : K)‖ < 1 := by
  intro ρ R x y h
  apply (jetModelBall_residue_eq_iff _ _).mp
  rw [RingHom.comp_apply,← ResidueField.map_residue,← hb]
  exact congrArg k.subtype h

theorem transport_preimage_norm_pair (α : U →+* B) [IsLocalHom α]
    (γ : V →+* B) [IsLocalHom γ] (k : Subfield (ResidueField B)) [Algebra O k]
    (β : O →+* B) (hb : ∀ y, k.subtype (algebraMap O k y) = residue B (β y)) :
    let ρ := (ResidueField.map α).comp (residue U)
    let σ := (ResidueField.map γ).comp (residue V)
    let R := transportPreimage ρ k
    let S := transportPreimage σ k
    letI : Algebra R k := (transportPreimageMap ρ k).toAlgebra
    letI : Algebra S k := (transportPreimageMap σ k).toAlgebra
    (∀ (x : R) (y : O), algebraMap R k x = algebraMap O k y →
      ‖((α.comp R.subtype) x : K) - (β y : K)‖ < 1) ∧
    (∀ (x : S) (y : O), algebraMap S k x = algebraMap O k y →
      ‖((γ.comp S.subtype) x : K) - (β y : K)‖ < 1) :=
  ⟨transport_preimage_norm α k β hb,transport_preimage_norm γ k β hb⟩

theorem transport_preimage_norm_direct (α : U →+* B) [IsLocalHom α]
    (γ : V →+* B) [IsLocalHom γ] (k : Subfield (ResidueField B)) :
    let ρ := (ResidueField.map α).comp (residue U)
    let σ := (ResidueField.map γ).comp (residue V)
    let R := transportPreimage ρ k
    let S := transportPreimage σ k
    letI : Algebra R k := (transportPreimageMap ρ k).toAlgebra
    letI : Algebra S k := (transportPreimageMap σ k).toAlgebra
    ∀ (x : R) (y : S), algebraMap R k x = algebraMap S k y →
      ‖((α.comp R.subtype) x : K) - ((γ.comp S.subtype) y : K)‖ < 1 := by
  intro ρ σ R S x y h
  apply (jetModelBall_residue_eq_iff _ _).mp
  rw [RingHom.comp_apply,RingHom.comp_apply,← ResidueField.map_residue α,← ResidueField.map_residue γ]
  exact congrArg k.subtype h
#print axioms transport_preimage_norm_pair
#print axioms transport_preimage_norm_direct
end Q484.Crystal


