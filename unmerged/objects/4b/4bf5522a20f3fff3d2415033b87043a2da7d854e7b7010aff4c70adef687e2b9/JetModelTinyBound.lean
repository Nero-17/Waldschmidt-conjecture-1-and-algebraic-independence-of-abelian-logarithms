import Q484.CrystalFull.JetModelHenselCharts
namespace Q484.CrystalFull
open Q484.Crystal WeierstrassCurve.Affine Polynomial
set_option maxHeartbeats 1200000

theorem jetModelTinyBound {k : Type} [Field k] [DecidableEq k] (D : WeierstrassCurve k)
    (m : ℕ) (hm : m ∣ 2) (nz : (m:k) ≠ 0) (test : JetModelDivisionTest D m) :
    Finite {P : D.toAffine.Point // m • P = 0} ∧
    Nat.card {P : D.toAffine.Point // m • P = 0} ≤ m^2 := by
  classical
  have n : ((m:ℤ):k) ≠ 0 := by simpa using nz
  let f := D.ΨSq m
  have nf : f ≠ 0 := D.ΨSq_ne_zero n
  let T := {P : D.toAffine.Point // m • P = 0}
  have root (p : T) (np : p.val ≠ 0) : affineCoords D.toAffine p.val false ∈ f.roots.toFinset := by
    apply Multiset.mem_toFinset.mpr
    apply (mem_roots nf).mpr
    obtain ⟨p,h⟩ := p
    cases p with
    | zero => exact (np rfl).elim
    | some x y g => exact (test x y g).mp h
  let s : T → Option (↥f.roots.toFinset) :=
    fun p => if h : p.val = 0 then none else some ⟨_,root p h⟩
  have inj : Function.Injective s := by
    intro p q eq
    unfold s at eq
    split at eq <;> split at eq
    · rename_i hp hq; exact Subtype.ext (hp.trans hq.symm)
    · contradiction
    · contradiction
    · rename_i hp hq
      have ex := congrArg Subtype.val (Option.some.inj eq)
      rcases (trace_slope_coordinate_iff D.toAffine p.val q.val hp hq).mp ex with e|e
      · exact Subtype.ext e.symm
      have ht := jetLabelMultiple hm p.property
      rw [two_nsmul,← eq_neg_iff_add_eq_zero] at ht
      exact Subtype.ext (ht.trans e.symm)
  refine ⟨Finite.of_injective _ inj,?_⟩
  have le := Nat.card_le_card_of_injective s inj
  rw [Nat.card_eq_fintype_card (α := Option (↥f.roots.toFinset)),Fintype.card_option,Fintype.card_coe] at le
  have deg := D.natDegree_ΨSq n
  rw [Int.natAbs_natCast] at deg
  have pos := Nat.pos_of_ne_zero (show m ≠ 0 from fun e => nz (by rw [e,Nat.cast_zero]))
  exact le.trans (by
    have b := f.roots.toFinset_card_le.trans (card_roots' f)
    change f.natDegree = m^2 - 1 at deg
    have := pow_pos pos 2
    omega)
end Q484.CrystalFull


