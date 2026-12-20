import Mathlib
namespace Q484.CrystalFull
open DividedPowerAlgebra Finset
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
    simp only [nsmul_eq_mul,Algebra.smul_def]
    ring
  have a : ∀ n u v, b (n,u+v) = (antidiagonal n).sum
      fun (i,j) => b (i,u) * b (j,v) := by
    intro n u v
    unfold b
    dsimp only
    rw [(Commute.all u v).add_pow',Finset.sum_smul]
    refine Finset.sum_congr rfl ?_
    rintro ⟨i,j⟩ h
    have eq : i+j=n := mem_antidiagonal.mp h
    subst n
    dsimp only
    rw [smul_mul_assoc,mul_smul_comm,hm,← mul_smul]
    simp only [nsmul_eq_mul,Algebra.smul_def,map_mul,map_natCast]
    have hn : algebraMap U S (algebraMap ℕ U ((i+j).choose i)) = algebraMap ℕ S ((i+j).choose i) := by
      exact map_natCast (algebraMap U S) _
    rw [hn]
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
    | zero =>
      rw [add_zero, Nat.choose_self, one_smul]
      change transportFreeJet U (m+1) * 1 = _
      exact mul_one _
    | succ n =>
      apply TrivSqZeroExt.ext
      · rw [TrivSqZeroExt.fst_mul,TrivSqZeroExt.fst_smul]
        change dp U (m+1) 1 * dp U (n+1) 1 =
          (m+1+(n+1)).choose (m+1) • dp U (m+1+(n+1)) 1
        rw [dp_mul]
      · rw [TrivSqZeroExt.snd_mul,TrivSqZeroExt.snd_smul]
        change dp U (m+1) (1:U) * dp U n (1:U) + dp U m (1:U) * dp U (n+1) (1:U) =
          (m+1+(n+1)).choose (m+1) • dp U (m+1+n) (1:U)
        rw [dp_mul,dp_mul,show m+1+n=m+(n+1) by omega,
          show m+1+(n+1) = (m+(n+1)).succ by omega, ← add_smul]
        congr 1
        exact (Nat.add_comm _ _).trans (Nat.choose_succ_succ _ _).symm
theorem transportFreeDerivative (U : Type*) [CommRing U] :
    ∃ δ : Derivation U (DividedPowerAlgebra U U) (DividedPowerAlgebra U U),
      ∀ n : ℕ, δ (dp U (n+1) 1) = dp U n 1 := by
  obtain ⟨f,hf⟩ := transportFreeLift (U:=U) (transportFreeJet U) rfl
    (transportFreeJet_mul (U:=U))
  have fst : (TrivSqZeroExt.fstHom U (DividedPowerAlgebra U U) (DividedPowerAlgebra U U)).comp f =
      AlgHom.id U (DividedPowerAlgebra U U) := by
    apply DividedPowerAlgebra.algHom_ext
    intro n a
    change (f (dp U n a)).fst = dp U n a
    rw [hf,TrivSqZeroExt.fst_smul]
    have e : (transportFreeJet U n).fst = dp U n 1 := by
      cases n with
      | zero => rw [dp_zero]; rfl
      | succ => rfl
    rw [e,← dp_smul,smul_eq_mul,mul_one]
  have hfst (x : DividedPowerAlgebra U U) : (f x).fst = x := DFunLike.congr_fun fst x
  let d : DividedPowerAlgebra U U →ₗ[U] DividedPowerAlgebra U U :=
    { toFun := fun x => (f x).snd
      map_add' := by intros; rw [map_add]; rfl
      map_smul' := by intros; rw [map_smul]; rfl }
  have hd (x y : DividedPowerAlgebra U U) : d (x*y) = x • d y + y • d x := by
    change (f (x*y)).snd = x * (f y).snd + y * (f x).snd
    rw [map_mul,TrivSqZeroExt.snd_mul,hfst,hfst,mul_comm y]
    rfl
  refine ⟨Derivation.mk' d hd,fun n => ?_⟩
  change (f (dp U (n+1) 1)).snd = _
  rw [hf,one_pow,one_smul]
  rfl
#print axioms transportFreeDerivative
end
end Q484.CrystalFull














