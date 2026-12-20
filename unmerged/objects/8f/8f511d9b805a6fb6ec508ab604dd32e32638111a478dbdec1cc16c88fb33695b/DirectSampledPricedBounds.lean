import Q484.SignedFull.DirectSampledMass
namespace Q484.Signed.Direct
open Q484.HeightGrid Q484.Smooth Q484.Tensor Q484.Crystal Q484.Criterion Q484.Readout MvPolynomial
open scoped Classical
variable {F A X Ξ Y I J V W : Type} [Field F] [CharZero F] [Fintype X] [DecidableEq X]
  {m s r : ℕ}
set_option maxHeartbeats 2000000

theorem sampled_priced_bounds [Fintype (Word I J r)] (places : Finset V)
    (letters : ↥places → Ξ → Matrix X X (MvPolynomial (MarkParam I J) F))
    (digits : Fin (m*s) × Bool → ℤ → List Ξ) (u : Fin (m*s) × Bool → ℕ → ℤ)
    (w : Fin (m*s) × Bool → ℕ → F) (c : Fin (m*s) × Bool → Matrix X X F) (S : Finset ℕ)
    (z : F) (words : W → List (Fin (m*s) × Bool))
    (out : Word I J r → Matrix Y X F) (input : Matrix X Y F)
    {n len deg : ℕ} (hlen : ∀ l, (words l).length ≤ n)
    (hl : ∀ t z, (digits t z).length ≤ len)
    {A b M P₀ rad br : ℝ} (hA : 0 ≤ A) (hb : 0 ≤ b) (hM : (deg : ℝ) ≤ M)
    (hp : ∀ v (σ : F →ₐ[ℚ] ℂ) q x, ∑ y, nodeMass σ 1 (letters v q x y) ≤ (2:ℝ)^M)
    (hw : ∀ (σ : F →ₐ[ℚ] ℂ) t x,
      (∑ k ∈ S, ‖σ (w t k)‖) + (∑ y, ‖σ (c t x y)‖) ≤ (2:ℝ)^b)
    (hz : ∀ σ : F →ₐ[ℚ] ℂ, ‖σ z‖ ≤ (2:ℝ)^A)
    (ho : ∀ (σ : F →ₐ[ℚ] ℂ) i, (∑ q, ∑ x, ‖σ (out q i x)‖) ≤ (2:ℝ)^b*((2:ℝ)^M)^(len+1))
    (hi : ∀ (σ : F →ₐ[ℚ] ℂ) x k, ‖σ (input x k)‖ ≤ (2:ℝ)^b*((2:ℝ)^M)^(len+1))
    (hsize : A+(b+M*((len:ℝ)+1))*((n:ℝ)+2) ≤ P₀*rad^br) :
    let poly := fun v t => (∑ k ∈ S, (C (w t k) : MvPolynomial (MarkParam I J) F) •
      sampledOps (letters v) digits u t k) + (c t).map C
    let P := gridPolynomial places poly z words out input
    ((n*(len*deg) : ℕ) : ℝ) ≤ P₀*rad^br ∧
    (∀ v ∈ places, ∀ σ i j, ∑ q, nodeMass σ 1 (P v i j q) ≤ (2:ℝ)^(P₀*rad^br)) := by
  intro poly P
  have hm : 0 ≤ M := (Nat.cast_nonneg _).trans hM
  let B := b+M*((len:ℝ)+1)
  have hB : 0 ≤ B := by unfold B; positivity
  have he : (2:ℝ)^b*((2:ℝ)^M)^(len+1) = (2:ℝ)^B := by
    rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2) M,
      ← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
    push_cast
    rfl
  constructor
  · push_cast
    apply le_trans _ hsize
    rw [mul_comm (n:ℝ),mul_comm (len:ℝ)]
    refine le_add_of_nonneg_of_le hA (mul_le_mul ?_ (by linarith) (by positivity) hB)
    exact le_add_of_nonneg_of_le hb (mul_le_mul hM (by linarith) (by positivity) hm)
  · refine sampled_grid_mass places letters digits u w c S z words out input (fun _ => (2:ℝ)^M)
      (fun _ => by positivity) (fun _ => B) hp ?_ hz (ao := B) (ai := B)
      (fun σ i => (ho σ i).trans_eq he) (fun σ i j => (hi σ i j).trans_eq he) ?_
    · intro σ t x
      have hone := Real.one_le_rpow (by norm_num : (1:ℝ) ≤ 2) hm
      rw [← he]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (hw σ t x) (by positivity : 0 ≤ ((2:ℝ)^M)^(len+1)))
      rw [add_mul,Finset.sum_mul]
      refine add_le_add (Finset.sum_le_sum fun k _ => ?_)
        (le_mul_of_one_le_right (Finset.sum_nonneg fun _ _ => norm_nonneg _) (one_le_pow₀ hone))
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      have prod (l : List Ξ) : (l.map fun _ => (2:ℝ)^M).prod = ((2:ℝ)^M)^l.length := by
        induction l with
        | nil => simp
        | cons a l ih => simp [ih,pow_succ']
      rw [prod]
      exact pow_le_pow_right₀ hone ((hl t _).trans (Nat.le_succ _))
    · intro l
      have total (q : List (Fin (m*s) × Bool)) : (q.map fun _ => B).sum = (q.length:ℝ)*B := by
        induction q with
        | nil => simp
        | cons a q ih => simp [ih,add_mul,add_comm]
      rw [total]
      have hn : ((words l).length : ℝ) ≤ n := by exact_mod_cast hlen l
      apply le_trans _ hsize
      change A+B+(((words l).length:ℝ)*B+B) ≤ A+B*((n:ℝ)+2)
      nlinarith [mul_le_mul_of_nonneg_right hn hB]

#print axioms sampled_priced_bounds
end Q484.Signed.Direct
