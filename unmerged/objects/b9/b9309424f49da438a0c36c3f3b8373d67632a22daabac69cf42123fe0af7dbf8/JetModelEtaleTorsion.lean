import Q484.CrystalFull.JetModelStrict
import Q484.HeightFull.EtaleSplit

namespace Q484.CrystalFull
open Q484.Crystal Q484.Height IsLocalRing WeierstrassCurve.Affine
set_option maxHeartbeats 900000

/-- Field-valued points of the affine complement of the identity in E[N]. -/
def JetModelEtaleTorsion {A : Type} [CommRing A] (W : WeierstrassCurve A) (N : ℕ) : Prop :=
  ∃ (B : Type) (_ : CommRing B) (_ : Algebra A B) (_ : Module.Finite A B)
    (_ : Algebra.Etale A B), Module.finrank A B + 1 = N^2 ∧
    ∃ x y : B, ∀ (F : Type) [Field F] [DecidableEq F] [Algebra A F],
      ∃ e : (B →ₐ[A] F) ≃ {P : (W.map (algebraMap A F)).toAffine.Point // N • P = 0 ∧ P ≠ 0},
        ∀ f, f x = affineCoords _ (e f).val false ∧ f y = affineCoords _ (e f).val true

private noncomputable def jetModelEtaleOption {G U : Type} [AddCommGroup G]
    (N : ℕ) (e : U ≃ {P : G // N • P = 0 ∧ P ≠ 0}) :
    Option U ≃ {P : G // N • P = 0} := by
  classical
  let t : Option (U) ≃ {P : G // N • P = 0} :=
    { toFun := fun f => match f with
        | none => ⟨0,smul_zero N⟩
        | some q => ⟨(e q).val,(e q).property.1⟩
      invFun := fun p => if h : p.val = 0 then none else some (e.symm ⟨p.val,p.property,h⟩)
      left_inv := by
        rintro (_|q)
        · simp
        · simp only [dif_neg (e q).property.2]; exact congrArg some (e.symm_apply_apply q)
      right_inv := by
        intro p
        by_cases h : p.val = 0
        · simp only [dif_pos h]; exact Subtype.ext h.symm
        · simp only [dif_neg h]; have eq := congrArg Subtype.val (e.apply_symm_apply ⟨p.val,p.property,h⟩); exact Subtype.ext eq }
  exact t

theorem jetModelEtaleTorsion_count {A : Type} [CommRing A] [IsLocalRing A]
    [IsSepClosed (ResidueField A)] [DecidableEq (ResidueField A)]
    (W : WeierstrassCurve A) (N : ℕ) (et : JetModelEtaleTorsion W N) :
    Nat.card {P : (W.map (algebraMap A (ResidueField A))).toAffine.Point // N • P = 0} = N^2 := by
  classical
  obtain ⟨B,_,_,_,_,rank,x,y,reps⟩ := et
  obtain ⟨e,_⟩ := reps (ResidueField A)
  let t := jetModelEtaleOption N e
  haveI : Finite (B →ₐ[A] ResidueField A) := inferInstance
  have ecard := Nat.card_congr t
  letI := Fintype.ofFinite (B →ₐ[A] ResidueField A)
  rw [Nat.card_eq_fintype_card,Fintype.card_option,← Nat.card_eq_fintype_card,etale_point_count,rank] at ecard
  exact ecard.symm

theorem jetModelEtaleTorsion_sections {A F : Type} [CommRing A] [HenselianLocalRing A]
    [Field F] [DecidableEq F] [DecidableEq (ResidueField A)]
    (W : WeierstrassCurve A) (N : ℕ) (et : JetModelEtaleTorsion W N) (ι : A →+* F) :
    JetModelStrictSections ι (W.map ι) (W.map (algebraMap A (ResidueField A))) N := by
  obtain ⟨B,_,_,_,_,_,x,y,reps⟩ := et
  obtain ⟨e,xy⟩ := reps (ResidueField A)
  letI : Algebra A F := ι.toAlgebra
  obtain ⟨g,uv⟩ := reps F
  intro T ht nt
  obtain ⟨f,hf⟩ := e.surjective ⟨T,ht,nt⟩
  obtain ⟨s,hs⟩ := etale_lift f
  obtain ⟨hx,hy⟩ := xy f
  rw [hf] at hx hy
  refine ⟨s x,s y,(hs x).trans hx,(hs y).trans hy,?_⟩
  let q := (Algebra.ofId A F).comp s
  change ∃ h : (W.map (algebraMap A F)).toAffine.Nonsingular (q x) (q y),
    N • (Point.some _ _ h : (W.map (algebraMap A F)).toAffine.Point) = 0
  rw [(uv q).1,(uv q).2]
  have h := (g q).property
  generalize (g q).val = P at h ⊢
  cases P with
  | zero => exact (h.2 rfl).elim
  | some a b p => exact ⟨p,h.1⟩
end Q484.CrystalFull
