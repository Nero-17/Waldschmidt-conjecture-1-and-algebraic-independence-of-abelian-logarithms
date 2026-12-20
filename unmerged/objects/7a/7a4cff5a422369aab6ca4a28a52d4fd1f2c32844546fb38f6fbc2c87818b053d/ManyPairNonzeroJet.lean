import Q484.JointCrystal.ManyArithmetic
import Q484.JointCrystal.ManyNodeGrid
namespace Q484.JointCrystal
open Q484.CrystalFull Q484.Crystal Q484.Criterion Filter
open scoped Classical
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
variable {S : Type} [Fintype S] [DecidableEq S] [Nonempty S]
private theorem detTest (r : ℕ) : ∃ L : Form S r, ∀ (A : Frame ℂ) (B : S → Frame ℂ),
    L (pairColumn r A B) = A.det^r := by
  induction r with
  | zero =>
    refine ⟨LinearMap.proj (fun i => Fin.elim0 i),?_⟩
    intros
    simp [pairColumn]
  | succ r ih =>
    obtain ⟨L,hL⟩ := ih
    refine ⟨pairMinor none 0 0 L,fun A B => ?_⟩
    rw [pairMinor_apply,hL]
    change (A.adjugate * A) 0 0 * _ = _
    rw [Matrix.adjugate_mul, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, pow_succ]
    ring

theorem manyPairNonzeroJet (r : ℕ) (A : Frame ℂ) (hf : A.det ≠ 0)
    (f : MvPolynomial (Empty ⊕ Slots S) ℚ) (anchor : S → Fin 5 → ℕ) :
    ∀ᶠ m : ℕ in atTop, ∀ D : ℕ, 1 ≤ D → ∀ a : ManyNode S D, manyNodeNat a = anchor →
      ∃ i, ((2:ℝ)^(m^4))⁻¹ < ‖manyPhysicalJet (r+1) A (manyGridValue f) a i‖ := by
  let s := Classical.arbitrary S
  let vec := fun u : S → Fin 5 → ℕ =>
    pairColumn (r+1) A (fun i => A * fiveShears (fun t => (u i t : ℂ)))
  let y := fun z : ℕ => fun (_ : S) (t : Fin 5) => if t = 0 then z else 0
  let c := fun z => manyAnchorValue f (y z) / manyAnchorValue f anchor
  obtain ⟨L,hL⟩ := detTest (S:=S) r
  obtain ⟨T,hT⟩ := detTest (S:=S) (r+1)
  have test (z : ℕ) : pairMinor (some s) 0 1 L (vec (y z)) = A.det^(r+1)*z := by
    unfold vec
    rw [pairMinor_apply,hL]
    simp only [Option.elim_some,← Matrix.mul_assoc,Matrix.adjugate_mul,Matrix.smul_mul,
      Matrix.smul_apply,smul_eq_mul,Matrix.one_mul]
    simp [fiveShears,upperShear,lowerShear,y,Matrix.mul_apply,Fin.sum_univ_two,pow_succ]
    <;> ring
  have nz : ∃ z : ℕ, z ≤ 1 ∧ vec (y z) - c z • vec anchor ≠ 0 := by
    by_contra! he
    have step (z : ℕ) (hz : z ≤ 1) : vec (y z) = vec anchor := by
      have eq := sub_eq_zero.mp (he z hz)
      have h := congrArg T eq
      rw [map_smul,smul_eq_mul] at h
      unfold vec at h
      rw [hT,hT] at h
      have hc : c z = 1 := mul_right_cancel₀ (pow_ne_zero (r+1) hf) (h.symm.trans (one_mul _).symm)
      rw [eq,hc,one_smul]
    have h := (test 1).symm.trans ((congrArg (pairMinor (some s) 0 1 L)
      ((step 1 le_rfl).trans (step 0 (by decide)).symm)).trans (test 0))
    simp [hf] at h
  obtain ⟨z,hz,hne⟩ := nz
  have ht : Tendsto (fun m : ℕ => ((2:ℝ)^(m^4))⁻¹) atTop (nhds 0) :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2) |>.comp
      (tendsto_pow_atTop (by decide : 4 ≠ 0))).inv_tendsto_atTop
  filter_upwards [ht.eventually (gt_mem_nhds (norm_pos_iff.mpr hne))] with m hm
  intro D hD a ha
  obtain ⟨i,hi⟩ := manyNode_exists (D:=D) (y z) (by
    intro k t
    unfold y
    split <;> omega)
  refine ⟨i,?_⟩
  rw [manyPhysicalJet_eq]
  simp only [transformedSample,one_smul,manyGridValue_anchor,manyGridVector,manyNodeMatrix,hi,ha]
  exact hm
#print axioms manyPairNonzeroJet
end Q484.JointCrystal
