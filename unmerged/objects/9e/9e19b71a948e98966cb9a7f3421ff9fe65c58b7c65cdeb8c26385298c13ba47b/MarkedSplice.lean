import Q484.Local.PlaceIndex
import Q484.HeightFull.MarkedOrbitReceive
open NumberField IsDedekindDomain Q484.Local
open scoped Classical
namespace Q484.HeightFull
noncomputable section
variable {L F R : Type} [Field L] [NumberField L] [Field F] [NumberField F] [Algebra L F]
    (place : Ideal (𝓞 L)) [place.IsMaximal]
    (away : FinitePlace F → Finset R)
    (atp : ↥(primesOverFinset place (𝓞 F)) → Finset R)

def markedSplice (w : FinitePlace F) : Finset R :=
  if h : w ∈ receivingPlaces F place then atp ((receivingIndex F place).symm ⟨w,h⟩) else away w

theorem markedSpliceAt (v : ↥(primesOverFinset place (𝓞 F))) :
    markedSplice place away atp (placeIndex F place v) = atp v := by
  have he := (receivingIndex F place v).property
  change placeIndex F place v ∈ receivingPlaces F place at he
  rw [markedSplice,dif_pos he]
  exact congrArg atp ((receivingIndex F place).symm_apply_apply v)

theorem markedSpliceAway (w : FinitePlace F) (hw : w ∉ receivingPlaces F place) :
    markedSplice place away atp w = away w := by rw [markedSplice,dif_neg hw]

theorem markedSpliceRate [Add R] {T : Type} [Fintype T] (shift : T → R) (b : ℕ)
    (rate : ∀ v x, (Finset.univ.filter fun a => x + shift a ∈ atp v).card * b ≤ Fintype.card T) :
    ∀ w ∈ receivingPlaces F place, ∀ x,
      (Finset.univ.filter fun a => x + shift a ∈ markedSplice place away atp w).card * b ≤
        Fintype.card T := by
  intro w hw x
  obtain ⟨v,_,rfl⟩ := Finset.mem_map.mp hw
  simp only [markedSpliceAt]
  exact rate v x

#print axioms markedSpliceAt
#print axioms markedSpliceAway
#print axioms markedSpliceRate
end
end Q484.HeightFull

