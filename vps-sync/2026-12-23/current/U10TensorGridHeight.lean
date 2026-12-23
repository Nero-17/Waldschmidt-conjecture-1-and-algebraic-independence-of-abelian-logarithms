import Q484.OneEquation.IntegerSites
import Q484.MixedFull.FixedTensorSample
import Q484.MixedFull.FixedTensorArch

namespace Q484.OneEquation
open Filter Q484.Scales Q484.MovingCompare
open scoped Classical
set_option maxHeartbeats 1600000
variable {L Vars : Type} [Field L] [NumberField L] [DecidableEq Vars] {k d : ℕ}

theorem u10TensorGridHeight
    (tensor : (Fin k → Fin d) → MvPolynomial Vars L) (h₀ : (Fin k → Fin d) → L) :
    ∃ c₀ A₁ deg : ℕ, 0 < c₀ ∧ ∀ m : ℕ, 2 ≤ m →
      ∀ (K : Type) [Field K] [Algebra L K],
        let tens := fun j => MvPolynomial.map (algebraMap L K) (tensor j)
        let b := (m:ℝ)^A₁
        1 ≤ b ∧ (∀ j, (tens j).totalDegree ≤ deg) ∧
        (∀ j, (c₀:K) * algebraMap L K (h₀ j) ∈ (integralClosure ℤ K).toSubring) ∧
        (∀ ψ : K →+* ℂ, ∀ j, ‖ψ (algebraMap L K (h₀ j))‖ ≤ b) ∧
        ∀ x : Vars → ℤ, (∀ a, (x a).natAbs ≤ m^3) →
          let h₁ := fun j => MvPolynomial.eval (fun a => (x a : K)) (tens j)
          (∀ j, (c₀:K)*h₁ j ∈ (integralClosure ℤ K).toSubring) ∧
          ∀ ψ : K →+* ℂ, ∀ j, ‖ψ (h₁ j)‖ ≤ b := by
  obtain ⟨c₀,deg,hc,clear⟩ := Q484.Mixed.fixedTensorSample tensor h₀
  obtain ⟨A,hA⟩ := Q484.Mixed.fixedTensorArch tensor h₀ 3
  obtain ⟨N,hN⟩ := eventually_atTop.mp hA
  refine ⟨c₀,(N+1)*A,deg,hc,?_⟩
  intro m hm K _ _ tens b
  let n := m^(N+1)
  have hmn : m ≤ n := by
    simpa only [pow_one] using Nat.pow_le_pow_right (show 0 < m by omega) (show 1 ≤ N+1 by omega)
  have hn : N ≤ n :=
    (Nat.lt_two_pow_self (n := N)).le.trans
      ((Nat.pow_le_pow_left hm N).trans (Nat.pow_le_pow_right (by omega : 0 < m) (Nat.le_succ N)))
  have hb : (n:ℝ)^A = b := by simp only [n,b,Nat.cast_pow,pow_mul]
  obtain ⟨h₀d,h₁d,hdeg⟩ := clear K
  refine ⟨one_le_pow₀ (by exact_mod_cast (show 1 ≤ m by omega) : (1:ℝ) ≤ m),
    hdeg,h₀d,fun ψ j => ((hN n hn ψ).1 j).trans_eq hb,?_⟩
  intro x hx h₁
  have hx' (a : Vars) : |(x a : ℝ)| ≤ (n:ℝ)^3 := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    exact_mod_cast (hx a).trans (Nat.pow_le_pow_left hmn 3)
  exact ⟨h₁d x,fun ψ j => ((hN n hn ψ).2 x hx' j).trans_eq hb⟩

theorem u10IntegerSitesHeight {M D : ℕ → ℕ} (scale : PaperScale M D) (c : ℝ)
    (tensor : (Fin k → Fin d) → MvPolynomial Vars L) (h₀ : (Fin k → Fin d) → L) :
    ∃ c₀ A₁ deg : ℕ, 0 < c₀ ∧ ∀ᶠ r in atTop,
      let m := M r
      let size := ⌊(m:ℝ)*(D r:ℝ)^(2*exponent d k)*smoothR m^c⌋₊ + 1
      (m:ℝ)*(D r:ℝ)^(2*exponent d k)*smoothR m^c < size ∧
      Function.Injective (fun j : Fin size => (j.val : ℤ)) ∧
      ∀ (K : Type) [Field K] [Algebra L K] {ι : Type} (places : Finset ι),
        let grid := fun (_ : ι) (_ : Vars) (j : Fin size) => (j.val : ℤ)
        let tens := fun j => MvPolynomial.map (algebraMap L K) (tensor j)
        let h₁ := fun v (i : Vars → Fin size) j =>
          MvPolynomial.eval (fun a => (grid v a (i a) : K)) (tens j)
        let b := (m:ℝ)^A₁
        1 ≤ b ∧ (∀ j, (tens j).totalDegree ≤ deg) ∧
        (∀ j, (c₀:K)*algebraMap L K (h₀ j) ∈ (integralClosure ℤ K).toSubring) ∧
        (∀ ψ : K →+* ℂ, ∀ j, ‖ψ (algebraMap L K (h₀ j))‖ ≤ b) ∧
        (∀ v ∈ places, ∀ i j, (c₀:K)*h₁ v i j ∈ (integralClosure ℤ K).toSubring) ∧
        (∀ v ∈ places, ∀ i (ψ : K →+* ℂ) j, ‖ψ (h₁ v i j)‖ ≤ b) ∧
        ∀ v ∈ places, ∀ a i, (grid v a i).natAbs ≤ m^3 := by
  obtain ⟨c₀,A₁,deg,hc,h⟩ := u10TensorGridHeight tensor h₀
  refine ⟨c₀,A₁,deg,hc,?_⟩
  filter_upwards [integerSites scale d k c,scale.m_top.eventually (eventually_ge_atTop 2)]
    with r hsites hm
  intro m size
  obtain ⟨hs,hi,hg⟩ := hsites
  refine ⟨hs,hi,?_⟩
  intro K _ _ ι places grid tens h₁ b
  obtain ⟨hb,hd,hd₀,ha₀,he⟩ := h m hm K
  exact ⟨hb,hd,hd₀,ha₀,
    fun v _ i => (he (fun a => grid v a (i a)) (fun a => hg (i a))).1,
    fun v _ i => (he (fun a => grid v a (i a)) (fun a => hg (i a))).2,
    fun _ _ _ j => hg j⟩

#print axioms u10TensorGridHeight
#print axioms u10IntegerSitesHeight
end Q484.OneEquation
