import Q484.CrystalFull.TransportReferencePreimageMap
import Q484.CrystalFull.TransportActualMarked
namespace Q484.Crystal
open WeierstrassCurve Q484.CrystalFull IsLocalRing
universe u
variable {O F G : Type u} [CommRing O] [Field F] [Field G]
set_option maxHeartbeats 1800000

theorem transport_preimage_curve (ρ : O →+* G) (k : Subfield G)
    (D : WeierstrassCurve O) [D.IsElliptic]
    (mem : ∀ l, ρ (jetModelCoeffs D l) ∈ k) :
    ∃ T : WeierstrassCurve (transportPreimage ρ k), T.IsElliptic ∧
      T.map (transportPreimage ρ k).subtype = D := by
  let t (l : Fin 5) : transportPreimage ρ k := ⟨jetModelCoeffs D l,mem l⟩
  let T : WeierstrassCurve (transportPreimage ρ k) := ⟨t 0,t 1,t 2,t 3,t 4⟩
  have h : T.map (transportPreimage ρ k).subtype = D := by ext1 <;> rfl
  refine ⟨T,?_,h⟩
  constructor
  apply transport_preimage_unit ρ k
  change IsUnit ((transportPreimage ρ k).subtype T.Δ)
  rw [← WeierstrassCurve.map_Δ,h]
  exact D.isUnit_Δ

theorem transport_preimage_changed [IsLocalRing O]
    {B : Type*} [CommRing B]
    (j : B →+* O) (V : WeierstrassCurve B) [V.IsElliptic] (v : VariableChange B)
    (Y₀ Y : WeierstrassCurve (ResidueField O))
    (hd : (V.map j).map (residue O) = Y₀) (h : v.map ((residue O).comp j) • Y₀ = Y)
    (ι : ResidueField O →+* G) (k : Subfield G)
    (hy : ∀ l, ι (jetModelCoeffs Y l) ∈ k) :
    let S := transportPreimage (ι.comp (residue O)) k
    ∃ T : WeierstrassCurve S, T.IsElliptic ∧ T.map S.subtype = v.map j • V.map j := by
  apply transport_preimage_curve
  have he : (v.map j • V.map j).map (residue O) = Y := by
    rw [← WeierstrassCurve.map_variableChange,hd]
    exact h
  intro l
  have hx := hy l
  rw [← he] at hx
  fin_cases l <;> exact hx
#print axioms transport_preimage_changed
end Q484.Crystal
