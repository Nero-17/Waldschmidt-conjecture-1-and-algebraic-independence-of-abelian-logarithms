import Q484.Scales.PhysicalLimit

namespace Q484.Unnumbered20
open Q484.Scales Filter

/-- The multiplier of the radius counts the two endpoints, two
degrees per station in each copy, and the outer scalar. -/
private theorem u29_radius_count {U s : ℕ} (hu : 1024 ≤ U) (hs : s ≤ U) :
    U^100 * (2 + 2*s) + 1 ≤ U^500 := by
  have one : 1 ≤ U := by omega
  have hmul : 1 ≤ U^100 := one_le_pow₀ one
  have count : 2 + 2*s + 1 ≤ U^2 := by
    have h : 5 * U ≤ U * U := Nat.mul_le_mul_right U (by omega)
    rw [sq]
    omega
  calc
    _ ≤ U^100 * (2 + 2*s + 1) := by rw [Nat.mul_add (U^100) (2+2*s) 1, Nat.mul_one]; omega
    _ ≤ U^100 * U^2 := Nat.mul_le_mul_left _ count
    _ = U^(100+2) := (pow_add U 100 2).symm
    _ ≤ U^500 := Nat.pow_le_pow_right one (by decide)

private theorem u29_radius_degrees {b k s t : ℕ} (hk : k+1 ≤ b) :
    let D := b+k+1
    let N := t*(b+s*(b+b)+b)+b
    max (2*b+k+1) (D+D) ≤ 2*D ∧ D+t*(D+s*(2*D)+D) ≤ 2*N := by
  intro D N
  have hD : D ≤ 2*b := by unfold D; omega
  refine ⟨max_le (by unfold D; omega) (by omega), ?_⟩
  calc
    _ = (t*(2+2*s)+1)*D := by ring
    _ ≤ (t*(2+2*s)+1)*(2*b) := Nat.mul_le_mul_left _ hD
    _ = 2*N := by unfold N; ring

/-- One eventual threshold for all station counts. The logarithmic
radius constant in the network application can be taken to be 2. -/
theorem u29_fixed_degree_budget {seq deg : ℕ → ℕ} (scale : PaperScale seq deg)
    {k₀ : ℕ} (hk₀ : 0 < k₀) (C₀ : ℕ) :
    ∀ᶠ j in atTop,
      let U := auxU k₀ (seq j)
      let k := (seq j)^C₀
      let b : ℕ := 2^U
      let t := U^100
      ∀ s : ℕ, s ≤ U →
        let D := b+k+1
        let N := t*(b+s*(b+b)+b)+b
        k+1 ≤ b ∧ max (2*b+k+1) (D+D) ≤ 2*D ∧
        D+t*(D+s*(2*D)+D) ≤ 2*N ∧ N ≤ 2^(2*U) ∧ N ≤ 2^(2*U^2) := by
  filter_upwards [scale.physical_limit hk₀, scale.m_top.eventually (eventually_ge_atTop 2),
    scale.m_top.eventually (grid_size hk₀ (C₀+1)),
    scale.m_top.eventually (grid_size hk₀ 1)] with j lim hm hg h1
  intro U k b t s hs D N
  have hu : 1024 ≤ U := lim.1
  have size : U^500 ≤ seq j := lim.2.1
  have mb : seq j ≤ b := by simpa only [pow_one] using h1
  have hk : k+1 ≤ b :=
    (grid_degree_succ (e:=C₀) (n:=k) hm le_rfl).trans hg
  have count : t*(2+2*s)+1 ≤ b := (u29_radius_count hu hs).trans (size.trans mb)
  have radius : N ≤ 2^(2*U) := by
    calc
      N = (t*(2+2*s)+1)*b := by unfold N; ring
      _ ≤ b*b := Nat.mul_le_mul_right b count
      _ = 2^(2*U) := by unfold b; rw [two_mul U, pow_add]
  have sqU : U ≤ U^2 := by rw [sq]; exact Nat.le_mul_of_pos_right _ (by omega)
  obtain ⟨step,total⟩ := u29_radius_degrees (s:=s) (t:=t) hk
  exact ⟨hk,step,total,radius,radius.trans
    (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 2 sqU))⟩

#print axioms u29_fixed_degree_budget
end Q484.Unnumbered20
