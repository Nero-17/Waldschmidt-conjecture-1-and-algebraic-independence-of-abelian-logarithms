import Mathlib
namespace Q484.CrystalFull
open DividedPowerAlgebra
noncomputable section
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency true
variable {U S : Type*} [CommRing U] [CommRing S] [Algebra U S]

theorem transportFreeLift (E : ℕ → S) (h0 : E 0 = 1)
    (hm : ∀ m n : ℕ, E m * E n = (m+n).choose m • E (m+n)) :
    ∃ f : DividedPowerAlgebra U U →ₐ[U] S, ∀ n a, f (dp U n a) = a^n • E n := by
  let b : ℕ × U → S := fun p => p.2^p.1 • E p.1
  have z : ∀ a, b (0,a) = 1 := by simp [b,h0]
  have s : ∀ n (r a : U), b (n,r • a) = r^n • b (n,a) := by
    intro n r a
    simp only [b,smul_eq_mul,mul_pow,mul_smul]
  have m : ∀ i j a, b (i,a) * b (j,a) = (i+j).choose i • b (i+j,a) := by
    intro i j a
    simp only [b,smul_mul_assoc,mul_smul_comm,hm,← mul_smul,← pow_add]
    exact smul_comm _ _ _
  have a : ∀ n u v, b (n,u+v) = (Finset.antidiagonal n).sum
      fun (i,j) => b (i,u) * b (j,v) := by
    intro n u v
    unfold b
    dsimp only
    rw [(Commute.all u v).add_pow',Finset.sum_smul]
    refine Finset.sum_congr rfl ?_
    rintro ⟨i,j⟩ h
    have eq : i+j=n := Finset.mem_antidiagonal.mp h
    subst n
    dsimp only
    rw [smul_mul_assoc,mul_smul_comm,hm,← mul_smul,smul_comm (Nat.choose _ _)]
    simp only [nsmul_eq_mul,Algebra.smul_def,map_mul,map_natCast]
    ring
  exact ⟨DividedPowerAlgebra.lift' z s m a,DividedPowerAlgebra.lift'_apply_dp z s m a⟩

local notation "A" => DividedPowerAlgebra U U
def transportFreeJet (U : Type*) [CommRing U] : ℕ → TrivSqZeroExt
    (DividedPowerAlgebra U U) (DividedPowerAlgebra U U)
  | 0 => 1
  | n+1 => ⟨dp U (n+1) 1, dp U n 1⟩

theorem transportFreeJet_mul (m n : ℕ) :
    transportFreeJet U m * transportFreeJet U n =
      (m+n).choose m • transportFreeJet U (m+n) := by
  cases m with
  | zero => simp [transportFreeJet]
  | succ m =>
    cases n with
    | zero => simp [transportFreeJet]
    | succ n =>
      apply TrivSqZeroExt.ext
      · simp only [TrivSqZeroExt.fst_mul,TrivSqZeroExt.fst_smul,transportFreeJet,
          Nat.succ_add,dp_mul]
      · rw [TrivSqZeroExt.snd_mul,TrivSqZeroExt.snd_smul]
        change dp U (m+1) 1 * dp U n 1 + dp U m 1 * dp U (n+1) 1 =
          _ • dp U (m+1+n) 1
        rw [dp_mul,dp_mul,show m+1+n=m+(n+1) by omega, Nat.choose_succ_succ,add_smul,add_comm]
end
end Q484.CrystalFull
