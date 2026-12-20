import Q484.HeightFull.RankFineLimitFamily

namespace Q484.Height
noncomputable section

variable (p : ℕ) [Fact p.Prime] (X : Type*) [AddCommGroup X]

local instance rankFineResidue (n : ℕ) : Module (ZMod (p^n)) (X ⧸ rankFineLevel p X n) :=
  QuotientAddGroup.zmodModule fun x => ⟨x,rfl⟩

local instance rankFineIntegral (n : ℕ) : Module ℤ_[p] (X ⧸ rankFineLevel p X n) :=
  Module.compHom _ (PadicInt.toZModPow n)

theorem rankFineReduce_smul (n : ℕ) (a : ℤ_[p]) (x : X ⧸ rankFineLevel p X (n+1)) :
    rankFineReduce p X n (a • x) = a • rankFineReduce p X n x := by
  change rankFineReduce p X n ((PadicInt.toZModPow (n+1) a) • x) =
    (PadicInt.toZModPow n a) • rankFineReduce p X n x
  let k := (PadicInt.toZModPow (n+1) a).val
  have h : (k : ZMod (p^(n+1))) = PadicInt.toZModPow (n+1) a := ZMod.natCast_zmod_val _
  have g : (k : ZMod (p^n)) = PadicInt.toZModPow n a := by
    have he := congrArg (ZMod.castHom (pow_dvd_pow p (Nat.le_succ n)) (ZMod (p^n))) h
    rw [map_natCast] at he
    exact he.trans (DFunLike.congr_fun (PadicInt.zmod_cast_comp_toZModPow n (n+1) (Nat.le_succ n)) a)
  rw [← h,← g,Nat.cast_smul_eq_nsmul,Nat.cast_smul_eq_nsmul,map_nsmul]

def rankFineFamilySubmodule : Submodule ℤ_[p] (∀ n, X ⧸ rankFineLevel p X n) where
  __ := (rankFineFamily p X).toAddSubmonoid
  smul_mem' := by
    intro a x hx n
    exact (rankFineReduce_smul p X n a (x (n+1))).trans (congrArg (a • ·) (hx n))

instance rankFineFamilyModule : Module ℤ_[p] (rankFineFamily p X) :=
  inferInstanceAs (Module ℤ_[p] (rankFineFamilySubmodule p X))

variable [TopologicalSpace X] [IsTopologicalAddGroup X] [CompactSpace X] [T2Space X]

instance rankFineLimitModule : Module ℤ_[p] (rankFineLimit p X) :=
  (rankFineEquiv p X).module ℤ_[p]

theorem rankFineLimit_smul (n : ℕ) (a : ℤ_[p]) (x : rankFineLimit p X) :
    rankFineLimitProjection p X n (a • x) =
      (PadicInt.toZModPow n a).val • rankFineLimitProjection p X n x := by
  have h := congrArg (fun y : rankFineFamily p X => y.val n)
    (((rankFineEquiv p X).linearEquiv ℤ_[p]).map_smul a x)
  change rankFineLimitProjection p X n (a • x) =
    (PadicInt.toZModPow n a) • rankFineLimitProjection p X n x at h
  rw [h,← Nat.cast_smul_eq_nsmul (ZMod (p^n)),ZMod.natCast_zmod_val]

end
#print axioms rankFineLimit_smul
end Q484.Height
