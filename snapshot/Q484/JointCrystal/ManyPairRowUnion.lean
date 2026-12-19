import Q484.JointCrystal.ManyPairGrid
import Q484.AddChange.Union
import Q484.JointCrystal.ManyNodeSectionPure
namespace Q484.JointCrystal
open Q484.Height Q484.Height.MarkedProjection Q484.Local Q484.AddChange
open scoped Classical
set_option maxHeartbeats 1500000
theorem manyPairRowUnion {S K F G : Type} [Fintype S] [Field K] [Field F] [NumberField F]
    [Algebra K F] [DecidableEq F] {N : ℕ} {W : Option S → WeierstrassCurve.Affine K}
    (P : G → ManyNodePoints W F N) (B : G → Option S × Fin 2 → F) (y : G) (H : ℝ)
    (row : ∀ i : Option S,
      let a := gridPhysical (J:=fun _ : Fin 2 => Empty) (W i) 0 N (fun j => (P y i j).val)
        (fun _ l => Empty.elim l) (fun j => B y (i,j)) (fun _ l => Empty.elim l)
      jointEnvelope (fun z => ∃ j, ratio (point (manyPairValid P y) a) j = z) H) :
    jointEnvelope (fun z => ∃ j, ratio (point (manyPairValid P y) (manyPairValues P B y)) j = z)
      (Fintype.card (Option S) * H) := by
  let a := fun i : Option S => gridPhysical (J:=fun _ : Fin 2 => Empty) (W i) 0 N (fun j => (P y i j).val)
    (fun _ l => Empty.elim l) (fun j => B y (i,j)) (fun _ l => Empty.elim l)
  let family := fun i z => ∃ j, ratio (point (manyPairValid P y) (a i)) j = z
  refine (jointEnvelope_union (family:=family) row Finset.univ).mono ?_ (by simp)
  rintro z ⟨⟨_,j⟩,rfl⟩
  rcases j with _ | (u | (⟨⟨i,j⟩,l⟩ | ⟨⟨_,e⟩,_⟩))
  · exact ⟨none,Finset.mem_univ _,((),none),rfl⟩
  · refine ⟨none,Finset.mem_univ _,((),some (.inl u)),?_⟩
    simp [ratio,point,denom,coord,a,gridPhysical,manyPairValues]
  · exact ⟨i,Finset.mem_univ _,((),some (.inr (.inl (j,l)))),rfl⟩
  · exact Empty.elim e
#print axioms manyPairRowUnion
end Q484.JointCrystal
