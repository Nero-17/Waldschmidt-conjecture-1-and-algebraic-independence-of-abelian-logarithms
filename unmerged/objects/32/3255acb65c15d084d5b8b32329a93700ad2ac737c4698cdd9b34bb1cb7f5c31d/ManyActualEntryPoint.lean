import Q484.JointCrystal.ManyActualEntryResidues
namespace Q484.JointCrystal
open Q484.CrystalFull Q484.Crystal Q484.Readout Matrix
open scoped Classical
variable {K E S : Type} [NormedField K] [NormedField E]
    [Fintype S] [DecidableEq S] {N : ℕ}

theorem manyWordPoint_map (τ : K →+* E) (B : S → Frame K) (a : ManyNode S N)
    (fp fa : K) (j : Option (Letter S)) :
    τ (manyWordPoint B a fp fa j) =
      manyWordPoint (fun s => (B s).map τ) a (τ fp) (τ fa) j := by
  have hb : (manyJetBlock B).map τ = manyJetBlock (fun s => (B s).map τ) := by
    ext ⟨r,u,v⟩ ⟨t,z,x⟩
    simp only [manyJetBlock,leftFamily,Matrix.map_apply,Matrix.of_apply]
    split <;> cases r <;> simp [Matrix.one_apply,apply_ite]
  have hn (r : Option S) (u v : Fin 2) :
      τ ((r.elim 1 (manyNodeMatrix K a)) u v) =
        (r.elim 1 (manyNodeMatrix E a)) u v := by
    rw [← manyNodeBlock_cast, map_intCast, manyNodeBlock_cast]
  have had : (manyJetBlock B).adjugate.map τ =
      (manyJetBlock (fun s => (B s).map τ)).adjugate := by
    exact (τ.map_adjugate (manyJetBlock B)).trans (congrArg Matrix.adjugate hb)
  have he (i j : Letter S) := congrArg (fun A : Matrix (Letter S) (Letter S) E => A i j) had
  simp only [Matrix.map_apply] at he
  cases j with
  | none => simp [manyWordPoint]
  | some j =>
    simp only [manyWordPoint,Option.elim_some,mulVec,dotProduct,map_sum,map_mul,he]
    have hn' (i j : Letter S) : τ (manyJetBlock (manyNodeMatrix K a) i j) = manyJetBlock (manyNodeMatrix E a) i j := by
      by_cases h : i.1 = j.1 ∧ i.2.2 = j.2.2 <;> simp [manyJetBlock,leftFamily,h,hn]
    simp only [hn']
    simp [manyDirection,Matrix.one_apply,apply_ite]

#print axioms manyWordPoint_map
end Q484.JointCrystal



