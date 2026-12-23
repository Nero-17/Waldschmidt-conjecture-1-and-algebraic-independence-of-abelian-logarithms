import Q484.Height.SchemeFibre
import Q484.Height.CharacterPushout
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.Height
noncomputable section
variable {K I : Type} [Field K] [LinearOrder I] [Fintype I]
  {B G : Over (Spec (.of K))} {H : PairIndex I → Over (Spec (.of K))}
  (π : ∀ j, H j ⟶ B) (j : PairIndex I)

theorem n18CharacterArrow (u : G ⟶ (∏ᶜ fun _ : I => B)) (v : G ⟶ (∏ᶜ H))
    (sq : IsPullback u v (fibreBaseArrow I B) (fibreTupleArrow π))
    {Y : Over (Spec (.of K))} (p : Y ⟶ (∏ᶜ fun _ : I => B)) (q : Y ⟶ H j)
    (pb : IsPullback p q (Pi.π (fun _ : I => B) j.val.1) (π j)) :
    ∃! h : G ⟶ Y, h ≫ p = u ∧ h ≫ q = v ≫ Pi.π H j := by
  have h := congrArg (fun w => w ≫ Pi.π (fun _ : PairIndex I => B) j) sq.w
  have e : u ≫ Pi.π (fun _ : I => B) j.val.1 = (v ≫ Pi.π H j) ≫ π j := by
    simpa only [fibreBaseArrow,fibreTupleArrow,Category.assoc,Pi.lift_comp_π] using h
  exact ⟨pb.lift _ _ e,⟨pb.lift_fst _ _ e,pb.lift_snd _ _ e⟩,fun h hh =>
    pb.hom_ext (hh.1.trans (pb.lift_fst _ _ e).symm)
      (hh.2.trans (pb.lift_snd _ _ e).symm)⟩

variable [GrpObj B] [∀ j, GrpObj (H j)] [∀ j, IsMonHom (π j)]
def n18Axis (B : Over (Spec (.of K))) [GrpObj B] (i : I) :
    B ⟶ (∏ᶜ fun _ : I => B) :=
  Pi.lift fun k => if k = i then 𝟙 B else (1 : B ⟶ B)

theorem n18AxisRestriction {Y Z : Over (Spec (.of K))}
    (p : Y ⟶ (∏ᶜ fun _ : I => B)) (q : Y ⟶ H j)
    (pb : IsPullback p q (Pi.π (fun _ : I => B) j.val.1) (π j))
    (a : Z ⟶ B) (b : Z ⟶ Y)
    (axis : IsPullback a b (n18Axis B j.val.1) p) :
    ∃ e : Z ≅ H j, e.hom = b ≫ q ∧ e.hom ≫ π j = a := by
  have coord : n18Axis B j.val.1 ≫ Pi.π (fun _ : I => B) j.val.1 = 𝟙 B := by
    simp [n18Axis]
  have h : (π j ≫ n18Axis B j.val.1) ≫ Pi.π (fun _ : I => B) j.val.1 =
      𝟙 (H j) ≫ π j := by rw [Category.assoc,coord,Category.comp_id,Category.id_comp]
  let f := pb.lift _ _ h
  have fp : f ≫ p = π j ≫ n18Axis B j.val.1 := pb.lift_fst _ _ h
  have fq : f ≫ q = 𝟙 _ := pb.lift_snd _ _ h
  let g := axis.lift (π j) f fp.symm
  have ga : g ≫ a = π j := axis.lift_fst _ _ _
  have gb : g ≫ b = f := axis.lift_snd _ _ _
  have ha : (b ≫ q) ≫ π j = a := by
    rw [Category.assoc,← pb.w,← Category.assoc,← axis.w,Category.assoc,coord,Category.comp_id]
  have left : (b ≫ q) ≫ g = 𝟙 Z := by
    apply axis.hom_ext
    · rw [Category.assoc,ga,ha,Category.id_comp]
    · rw [Category.assoc,gb,Category.id_comp]
      apply pb.hom_ext
      · rw [Category.assoc,fp,← Category.assoc,ha,axis.w]
      · rw [Category.assoc,fq,Category.comp_id]
  have right : g ≫ b ≫ q = 𝟙 _ := by rw [← Category.assoc,gb,fq]
  exact ⟨⟨b ≫ q,g,left,right⟩,rfl,ha⟩

theorem n18AxisZero {Y Z : Over (Spec (.of K))}
    (p : Y ⟶ (∏ᶜ fun _ : I => B)) (q : Y ⟶ H j)
    (pb : IsPullback p q (Pi.π (fun _ : I => B) j.val.1) (π j))
    (i : I) (hi : j.val.1 ≠ i) (a : Z ⟶ B) (b : Z ⟶ Y)
    (axis : IsPullback a b (n18Axis B i) p) :
    ∃ t : B ⟶ Z, t ≫ a = 𝟙 B ∧ t ≫ b ≫ q = (1 : B ⟶ H j) := by
  have h : n18Axis B i ≫ Pi.π (fun _ : I => B) j.val.1 =
      (1 : B ⟶ H j) ≫ π j := by rw [MonObj.one_comp]; simp [n18Axis,hi]
  let f := pb.lift _ _ h
  have fp : f ≫ p = n18Axis B i := pb.lift_fst _ _ h
  have e : 𝟙 B ≫ n18Axis B i = f ≫ p := by rw [Category.id_comp,fp]
  refine ⟨axis.lift _ _ e,axis.lift_fst _ _ e,?_⟩
  rw [← Category.assoc,axis.lift_snd]
  exact pb.lift_snd _ _ h
end
end Q484.Height
