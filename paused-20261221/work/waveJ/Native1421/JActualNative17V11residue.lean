import Mathlib
namespace Q484.Native1421

theorem residueCommonMultiple17
    {I J G H : Type*} [Fintype I] [Fintype J] [Group G] [Group H]
    (u : I → G) (v : I → J → H)
    (hu : ∀ i, IsOfFinOrder (u i)) (hv : ∀ i j, IsOfFinOrder (v i j))
    (p s : ℕ) (hp : p.Prime) :
    ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ m : ℕ, n₀ ∣ m →
      p ^ s ∣ m ∧ (∀ i, u i ^ m = 1) ∧ (∀ i j, v i j ^ m = 1) := by
  classical
  let a : ℕ := ∏ i, orderOf (u i)
  let b : ℕ := ∏ i, ∏ j, orderOf (v i j)
  have ha : 0 < a := Finset.prod_pos (fun i _ => (hu i).orderOf_pos)
  have hb : 0 < b := Finset.prod_pos (fun i _ =>
    Finset.prod_pos (fun j _ => (hv i j).orderOf_pos))
  refine ⟨p ^ s * (a * b),Nat.mul_pos (pow_pos hp.pos _) (Nat.mul_pos ha hb),?_⟩
  intro m hm
  have hps : p ^ s ∣ m := dvd_trans (dvd_mul_right (p ^ s) (a * b)) hm
  have hab : a * b ∣ m := dvd_trans (dvd_mul_left (a * b) (p ^ s)) hm
  have ham : a ∣ m := dvd_trans (dvd_mul_right a b) hab
  have hbm : b ∣ m := dvd_trans (dvd_mul_left b a) hab
  refine ⟨hps, ?_, ?_⟩
  · intro i
    apply orderOf_dvd_iff_pow_eq_one.mp
    exact dvd_trans (Finset.dvd_prod_of_mem (fun k => orderOf (u k)) (Finset.mem_univ i)) ham
  · intro i j
    apply orderOf_dvd_iff_pow_eq_one.mp
    have hj : orderOf (v i j) ∣ ∏ k, orderOf (v i k) :=
      Finset.dvd_prod_of_mem (fun k => orderOf (v i k)) (Finset.mem_univ j)
    have hi : (∏ k, orderOf (v i k)) ∣ b :=
      Finset.dvd_prod_of_mem (fun k => ∏ l, orderOf (v k l)) (Finset.mem_univ i)
    exact dvd_trans hj (dvd_trans hi hbm)

theorem residueAndDisks17
    {I J G H L : Type*} [Fintype I] [Fintype J]
    [Group G] [Group H] [AddCommMonoid L]
    (u : I → G) (v : I → J → H)
    (hu : ∀ i, IsOfFinOrder (u i)) (hv : ∀ i j, IsOfFinOrder (v i j))
    (p s : ℕ) (hp : p.Prime)
    (l : I → L) (g : I → J → L)
    (diskL : I → Set L) (diskG : I → J → Set L)
    (hl : ∀ m : ℕ, p ^ s ∣ m → ∀ i, m • l i ∈ diskL i)
    (hg : ∀ m : ℕ, p ^ s ∣ m → ∀ i j, m • g i j ∈ diskG i j) :
    ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ m : ℕ, 0 < m → n₀ ∣ m →
      p ^ s ∣ m ∧ (∀ i, u i ^ m = 1) ∧ (∀ i j, v i j ^ m = 1) ∧
      (∀ i, m • l i ∈ diskL i) ∧ (∀ i j, m • g i j ∈ diskG i j) := by
  obtain ⟨n₀,hn₀,hmul⟩ := residueCommonMultiple17 u v hu hv p s hp
  refine ⟨n₀,hn₀,?_⟩
  intro m _ hm
  obtain ⟨hps,hpowU,hpowV⟩ := hmul m hm
  exact ⟨hps,hpowU,hpowV,hl m hps,hg m hps⟩

#print axioms residueAndDisks17
end Q484.Native1421
