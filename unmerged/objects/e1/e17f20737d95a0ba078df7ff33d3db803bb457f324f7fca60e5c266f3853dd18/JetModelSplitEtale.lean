import Q484.CrystalFull.JetModelUniversalLift
import Q484.CrystalFull.JetModelAffineBijective
namespace Q484.CrystalFull
open Q484.Crystal IsLocalRing WeierstrassCurve.Affine
set_option maxHeartbeats 1800000
private theorem coord_ext {k : Type} [Field k] [DecidableEq k] (W : WeierstrassCurve k)
    (P Q : W.toAffine.Point) (p : P ≠ 0) (q : Q ≠ 0)
    (x : affineCoords _ P false = affineCoords _ Q false)
    (y : affineCoords _ P true = affineCoords _ Q true) : P = Q := by
  cases P with
  | zero => exact (p rfl).elim
  | some a b h =>
    cases Q with
    | zero => exact (q rfl).elim
    | some c d g => rw [Point.some.injEq]; exact ⟨x,y⟩

theorem jetModelSplitEtale {A : Type} [CommRing A] [IsLocalRing A]
    [HenselianRing A (maximalIdeal A)] [IsAlgClosed (ResidueField A)]
    (W : WeierstrassCurve A) [W.IsElliptic] (n : ℕ) (unit : IsUnit (n:A))
    (count : ∀ p, TraceTorsionCount.{0} p)
    (test : ∀ (k : Type) [Field k] [DecidableEq k], ∀ (D : WeierstrassCurve k)
      [D.IsElliptic] (m : ℕ), (m:k) ≠ 0 → JetModelDivisionTest D m) :
    JetModelEtaleTorsion W n := by
  classical
  let k := ResidueField A
  letI := ringChar.charP k
  let D := W.map (residue A)
  have nz : (n:k) ≠ 0 := by simpa using (unit.map (residue A)).ne_zero
  have hn := Nat.pos_of_ne_zero (show n ≠ 0 from fun e => nz (by rw [e,Nat.cast_zero]))
  have card (m : ℕ) (dvd : m ∣ n) : Nat.card {P : D.toAffine.Point // m • P = 0} = m^2 :=
    count (ringChar k) k D m (Nat.pos_of_dvd_of_pos dvd hn)
      (fun h => nz ((CharP.cast_eq_zero_iff k (ringChar k) n).mpr (dvd_trans h dvd)))
  let I := {P : D.toAffine.Point // n • P = 0 ∧ P ≠ 0}
  obtain ⟨fin,sz⟩ := jetModelAffineSize hn (card n (dvd_refl _))
  letI : Fintype I := Fintype.ofFinite I
  choose x y hx hy lift using fun i : I =>
    jetModelUniversalLift W n unit card (test k D n nz) i.val i.property.1 i.property.2
  refine ⟨I → A,inferInstance,inferInstance,inferInstance,inferInstance,?_,x,y,?_⟩
  · rw [Module.finrank_pi_fintype,← Nat.card_eq_fintype_card]
    exact sz
  intro F _ _ _
  let j := algebraMap A F
  have nf : (n:F) ≠ 0 := by simpa using (unit.map j).ne_zero
  choose h t using fun i => lift i F j (test F (W.map j) n nf)
  let s : I → {P : (W.map j).toAffine.Point // n • P = 0 ∧ P ≠ 0} :=
    fun i => ⟨Point.some _ _ (h i),t i,fun e => by cases e⟩
  have reduce (a b : A) (e : j a = j b) : residue A a = residue A b := by
    by_contra ne
    have u := (residue_ne_zero_iff_isUnit (a-b)).mp (by rw [map_sub]; exact sub_ne_zero.mpr ne)
    exact (u.map j).ne_zero (by rw [map_sub,e,sub_self])
  have inj : Function.Injective s := by
    intro i l e
    have p := congrArg Subtype.val e
    change Point.some _ _ (h i) = Point.some _ _ (h l) at p
    rw [Point.some.injEq] at p
    exact Subtype.ext (coord_ext D _ _ i.property.2 l.property.2
      ((hx i).symm.trans ((reduce _ _ p.1).trans (hx l)))
      ((hy i).symm.trans ((reduce _ _ p.2).trans (hy l))))
  let e := jetModelSplitEval (A:=A) (I:=I) (F:=F)
  refine ⟨e.symm.trans (Equiv.ofBijective s (jetModelAffineBijective _ n nf count sz s inj)),?_⟩
  intro f
  obtain ⟨i,rfl⟩ := e.surjective f
  simp only [Equiv.trans_apply,Equiv.symm_apply_apply]
  exact ⟨rfl,rfl⟩
end Q484.CrystalFull
