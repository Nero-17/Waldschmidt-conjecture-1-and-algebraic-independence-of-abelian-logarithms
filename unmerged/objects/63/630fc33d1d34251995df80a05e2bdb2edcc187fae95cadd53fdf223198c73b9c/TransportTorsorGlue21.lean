import Q484.CrystalFull.TransportFractionZero

namespace Q484.Crystal
universe u
open Filter

private theorem torsorLift21 {B U : Type u} [CommRing B] [CommRing U]
    [Algebra B U] (d : B) [IsLocalization.Away d U] (z : U) :
    ∀ᶠ n : ℕ in atTop, ∃ b : B, algebraMap B U b = algebraMap B U d ^ n * z := by
  obtain ⟨⟨b,⟨_,n,rfl⟩⟩,hb⟩ := IsLocalization.surj (Submonoid.powers d) z
  change z * algebraMap B U (d ^ n) = algebraMap B U b at hb
  filter_upwards [eventually_ge_atTop n] with m hm
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hm
  exact ⟨b*d^t, by rw [map_mul,← hb,map_pow,map_pow,pow_add]; ring⟩

private theorem torsorKill21 {B U : Type u} [CommRing B] [CommRing U]
    [Algebra B U] (d : B) [IsLocalization.Away d U] (x y : B)
    (h : algebraMap B U x = algebraMap B U y) :
    ∀ᶠ n : ℕ in atTop, d^n * x = d^n * y := by
  obtain ⟨⟨_,m,rfl⟩,hm⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers d) U).mp h
  change d ^ m * x = d ^ m * y at hm
  filter_upwards [eventually_ge_atTop m] with n hn
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm,pow_add,mul_assoc,hm,mul_assoc]

theorem transportTorsorGlue21 {R : Type u} {ι : Type*} [CommRing R] [Fintype ι]
    (d : ι → R) (unit : ∀ N : ℕ, ∃ w : ι → R, ∑ k, w k * d k ^ N = 1)
    (B : ι → Type u) (C : ι → ι → Type u) (T : ι → ι → ι → Type u)
    [∀ i, CommRing (B i)] [∀ i j, CommRing (C i j)] [∀ k i j, CommRing (T k i j)]
    [∀ i, Algebra R (B i)] [∀ i j, Algebra R (C i j)]
    [∀ k i, Algebra (B i) (C k i)] [∀ k i j, Algebra (C i j) (T k i j)]
    [∀ k i, IsLocalization.Away (algebraMap R (B i) (d k)) (C k i)]
    [∀ k i j, IsLocalization.Away (algebraMap R (C i j) (d k)) (T k i j)]
    (l : ∀ i j, B i →+* C i j)
    (hl : ∀ i j x, l i j (algebraMap R (B i) x) = algebraMap R (C i j) x)
    (hr : ∀ i j x, algebraMap (B j) (C i j) (algebraMap R (B j) x) = algebraMap R (C i j) x)
    (p : ∀ k i j, C k i →+* T k i j) (q : ∀ k i j, C k j →+* T k i j)
    (hp : ∀ k i j x, p k i j (algebraMap (B i) (C k i) x) =
      algebraMap (C i j) (T k i j) (l i j x))
    (hq : ∀ k i j x, q k i j (algebraMap (B j) (C k j) x) =
      algebraMap (C i j) (T k i j) (algebraMap (B j) (C i j) x))
    (F : ∀ i j, C i j)
    (coc : ∀ k i j, q k i j (F k j) - p k i j (F k i) =
      algebraMap (C i j) (T k i j) (F i j)) :
    ∃ b : ∀ i, B i, ∀ i j, algebraMap (B j) (C i j) (b j) - l i j (b i) = F i j := by
  classical
  obtain ⟨n,hn⟩ := (eventually_all.mpr fun k => eventually_all.mpr fun i =>
    torsorLift21 (algebraMap R (B i) (d k)) (F k i)).exists
  choose a ha using hn
  have kill (k i j : ι) := torsorKill21 (U := T k i j) (algebraMap R (C i j) (d k))
    (algebraMap (B j) (C i j) (a k j) - l i j (a k i))
    (algebraMap R (C i j) (d k) ^ n * F i j) (by
      rw [map_sub,← hq,← hp,ha,ha,map_mul,map_mul,map_pow,map_pow,hq,hp,hr,hl,
        ← mul_sub,coc,map_mul,map_pow])
  obtain ⟨m,hm⟩ := (eventually_all.mpr fun k => eventually_all.mpr fun i =>
    eventually_all.mpr fun j => kill k i j).exists
  obtain ⟨w,hw⟩ := unit (m+n)
  refine ⟨fun i => ∑ k, algebraMap R (B i) (w k * d k ^ m) * a k i, ?_⟩
  intro i j
  rw [map_sum,map_sum,← Finset.sum_sub_distrib]
  calc
    _ = ∑ k, algebraMap R (C i j) (w k * d k ^ (m+n)) * F i j := by
      apply Finset.sum_congr rfl
      intro k _
      simp only [map_mul,map_pow,hr,hl]
      rw [← mul_sub,mul_assoc,hm k i j,
        pow_add]
      ring
    _ = F i j := by rw [← Finset.sum_mul,← map_sum,hw,map_one,one_mul]

#print axioms transportTorsorGlue21
end Q484.Crystal
