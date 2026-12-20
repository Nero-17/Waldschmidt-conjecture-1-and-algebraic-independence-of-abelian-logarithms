import Q484.JointCrystal.ManyActualEntryGrid
namespace Q484.JointCrystal
open Q484.Crystal Q484.CrystalFull Q484.Criterion Q484.Readout Matrix
variable {S K : Type} [Fintype S] [DecidableEq S] [Field K] {N : ℕ}

theorem many_zero_letter (B : S → Frame K) (x : Letter S → K) :
    (manyJetBlock B *ᵥ x) (none,0,0) = x (none,0,0) := by
  rw [manyJetBlock,manyLeft_apply]
  simp [Fin.sum_univ_two]

theorem many_scalar_receiving (h : ℕ) (B : S → Frame K) (a : ManyNode S N)
    (fp fa : K) (hb : ∀ s, (B s).det = 1) :
    manyReceivingJet h B a fp fa (fun _ => (none,0,0)) = 1 - fp/fa := by
  have aux (x : Letter S → K) :
      ((manyJetBlock B).adjugate *ᵥ x) (none,0,0) = x (none,0,0) := by
    rw [← many_zero_letter B ((manyJetBlock B).adjugate *ᵥ x),mulVec_mulVec,mul_adjugate,
      manyJetBlock_det B hb,one_smul,one_mulVec]
  simp [-mulVec_mulVec,manyReceivingJet,polyH,manyJetBlock_det B hb,pureCoordinates,aux,many_zero_letter,manyDirection]

theorem many_scalar_grid (h : ℕ) (a : Option (Letter S) → Fin N) :
    manyWordWeight a (fun _ : Fin (2*h) => (none,0,0)) =
      1 - (a none).val * ((a (some (none,0,0))).val : ℤ)^(2*h) := by
  simp [manyWordWeight]
end Q484.JointCrystal

