import Q484.CrystalFull.TransportTorsorGlue21
import Q484.CrystalFull.TransportTorsorUnit21

namespace Q484.Crystal
universe u
open Filter

private theorem sectionLift21 {B U : Type u} [CommRing B] [CommRing U]
    [Algebra B U] (d : B) [IsLocalization.Away d U] (z : U) :
    ∀ᶠ n : ℕ in atTop, ∃ b : B, algebraMap B U b = algebraMap B U d ^ n * z := by
  obtain ⟨⟨b,⟨_,n,rfl⟩⟩,hb⟩ := IsLocalization.surj (Submonoid.powers d) z
  change z * algebraMap B U (d ^ n) = algebraMap B U b at hb
  filter_upwards [eventually_ge_atTop n] with m hm
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hm
  exact ⟨b*d^t, by rw [map_mul,← hb,map_pow,map_pow,pow_add]; ring⟩

private theorem sectionKill21 {B U : Type u} [CommRing B] [CommRing U]
    [Algebra B U] (d : B) [IsLocalization.Away d U] (x y : B)
    (h : algebraMap B U x = algebraMap B U y) :
    ∀ᶠ n : ℕ in atTop, d^n * x = d^n * y := by
  obtain ⟨⟨_,m,rfl⟩,hm⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers d) U).mp h
  change d ^ m * x = d ^ m * y at hm
  filter_upwards [eventually_ge_atTop m] with n hn
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm,pow_add,mul_assoc,hm,mul_assoc]

theorem transportTorsorSection21 {R : Type u} {ι : Type*} [CommRing R] [Fintype ι]
    (d : ι → R) (hd : Ideal.span (Set.range d) = ⊤)
    (B : ι → Type u) (C : ι → ι → Type u) (T : ι → ι → ι → Type u)
    [∀ i, CommRing (B i)] [∀ i j, CommRing (C i j)] [∀ k i j, CommRing (T k i j)]
    [∀ i, Algebra R (B i)] [∀ i j, Algebra R (C i j)]
    [∀ i, IsLocalization.Away (d i) (B i)]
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
    ∃ b : ∀ i, B i, (∀ i j, algebraMap (B j) (C i j) (b j) - l i j (b i) = F i j) ∧
      ∀ b' : ∀ i, B i, (∀ i j, algebraMap (B j) (C i j) (b' j) - l i j (b' i) = F i j) →
        ∃! r : R, ∀ i, algebraMap R (B i) r = b' i - b i := by
  classical
  obtain ⟨b,hb⟩ := transportTorsorGlue21 d (transportTorsorUnit21 d hd)
    B C T l hl hr p q hp hq F coc
  refine ⟨b,hb,?_⟩
  intro b' hb'
  have compat (k i : ι) : l k i (b' k - b k) =
      algebraMap (B i) (C k i) (b' i - b i) := by
    rw [map_sub,map_sub]
    have h := (hb' k i).trans (hb k i).symm
    rw [sub_eq_iff_eq_add.mp h]
    abel
  obtain ⟨n,hn⟩ := (eventually_all.mpr fun k => sectionLift21 (d k) (b' k - b k)).exists
  choose a ha using hn
  have kill (k i : ι) := sectionKill21 (U := C k i) (algebraMap R (B i) (d k))
    (algebraMap R (B i) (a k)) (algebraMap R (B i) (d k) ^ n * (b' i - b i)) (by
      rw [hr,← hl k i,ha,map_mul,map_pow,hl,compat,map_mul,map_pow,hr])
  obtain ⟨m,hm⟩ := (eventually_all.mpr fun k => eventually_all.mpr fun i => kill k i).exists
  obtain ⟨w,hw⟩ := transportTorsorUnit21 d hd (m+n)
  let z := ∑ k, w k * d k ^ m * a k
  have hz (i : ι) : algebraMap R (B i) z = b' i - b i := by
    unfold z
    rw [map_sum]
    calc
      _ = ∑ k, algebraMap R (B i) (w k * d k ^ (m+n)) * (b' i - b i) := by
        apply Finset.sum_congr rfl
        intro k _
        simp only [map_mul,map_pow]
        rw [mul_assoc,hm k i,pow_add]
        ring
      _ = b' i - b i := by rw [← Finset.sum_mul,← map_sum,hw,map_one,one_mul]
  refine ⟨z,hz,?_⟩
  · intro r hr'
    have eqn (i : ι) : algebraMap R (B i) r = algebraMap R (B i) z := (hr' i).trans (hz i).symm
    obtain ⟨t,ht⟩ := (eventually_all.mpr fun i =>
      sectionKill21 (U := B i) (d i) r z (eqn i)).exists
    obtain ⟨v,hv⟩ := transportTorsorUnit21 d hd t
    change r = z
    calc
      r = (∑ i, v i * d i ^ t) * r := by rw [hv,one_mul]
      _ = (∑ i, v i * d i ^ t) * z := by
        rw [Finset.sum_mul,Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        rw [mul_assoc,ht i,mul_assoc]
      _ = z := by rw [hv,one_mul]

#print axioms transportTorsorSection21
end Q484.Crystal
