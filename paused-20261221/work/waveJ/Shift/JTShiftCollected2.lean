import Mathlib
open scoped BigOperators

namespace Q484.JTShiftHom
variable {K ι τ ρ : Type*} [Field K] [Fintype ι]

noncomputable def test (terms : Finset τ) (a : τ → K) (e : τ → ι → ℕ) (x : ι → K) : K :=
  ∑ t ∈ terms, a t * ∏ i, x i ^ e t i

lemma scale_zero (terms : Finset τ) (a : τ → K) (e : τ → ι → ℕ) (d : ℕ)
    (hd : ∀ t ∈ terms, ∑ i, e t i = d) (x : ι → K) (u : K) (hu : u ≠ 0) :
    test terms a e (fun i => u * x i) = 0 ↔ test terms a e x = 0 := by
  have h : test terms a e (fun i => u * x i) = u ^ d * test terms a e x := by
    unfold test
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro t ht
    simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hd t ht]
    ring
  rw [h, mul_eq_zero, or_iff_right (pow_ne_zero d hu)]

lemma same_rows [DecidableEq K] (rows : Finset ρ) (terms : Finset τ)
    (a : τ → K) (e : τ → ι → ℕ) (d : ℕ) (hd : ∀ t ∈ terms, ∑ i, e t i = d)
    (x : ρ → ι → K) (u : ρ → K) (hu : ∀ r ∈ rows, u r ≠ 0) :
    rows.filter (fun r => test terms a e (fun i => u r * x r i) = 0) =
      rows.filter (fun r => test terms a e (x r) = 0) := by
  apply Finset.filter_congr
  intro r hr
  exact scale_zero terms a e d hd (x r) (u r) (hu r hr)
end Q484.JTShiftHom

namespace JTShiftGeom
variable {ι α β : Type*} [DecidableEq α] [DecidableEq β]
theorem union_bound (s : Finset ι) (b : ι → Finset α) (C : ι → ℕ) (N G g : ℕ)
    (h : ∀ i ∈ s, (b i).card * N^2 ≤ C i * G^(g+1)) :
    (s.biUnion b).card * N^2 ≤ (∑ i ∈ s, C i) * G^(g+1) := by
  calc
    _ ≤ (∑ i ∈ s, (b i).card) * N^2 := Nat.mul_le_mul_right _ Finset.card_biUnion_le
    _ ≤ _ := by rw [Finset.sum_mul, Finset.sum_mul]; exact Finset.sum_le_sum h

theorem transfer (e : α ↪ β) (a : Finset α) (b : Finset β) (N G g C : ℕ)
    (hs : ∀ x ∈ a, e x ∈ b) (h : b.card * N^2 ≤ C * G^(g+1)) :
    a.card * N^2 ≤ C * G^(g+1) := by
  have hm : a.map e ⊆ b := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hy
    exact hs x hx
  have hc := Finset.card_le_card hm
  rw [Finset.card_map] at hc
  exact (Nat.mul_le_mul_right _ hc).trans h

theorem cover (s : Finset ι) (a : Finset α) (b : ι → Finset α) (t : ι → Finset β)
    (e : ι → α ↪ β) (C : ι → ℕ) (N G g : ℕ) (ha : ∀ x ∈ a, ∃ i ∈ s, x ∈ b i)
    (he : ∀ i ∈ s, ∀ x ∈ b i, e i x ∈ t i)
    (ht : ∀ i ∈ s, (t i).card * N^2 ≤ C i * G^(g+1)) :
    a.card * N^2 ≤ (∑ i ∈ s, C i) * G^(g+1) := by
  have hs : a ⊆ s.biUnion b := fun x hx => Finset.mem_biUnion.mpr (ha x hx)
  apply (Nat.mul_le_mul_right (N^2) (Finset.card_le_card hs)).trans
  exact union_bound s b C N G g fun i hi => transfer (e i) (b i) (t i) N G g (C i) (he i hi) (ht i hi)
end JTShiftGeom

namespace JTShiftDen
variable {ι R : Type*} [CommMonoidWithZero R] [Nontrivial R] [NoZeroDivisors R]

theorem commonDen_ne_zero (s : Finset ι) (d : ι → R) (hd : ∀ i ∈ s, d i ≠ 0) :
    (∏ i ∈ s, d i) ≠ 0 := by
  exact Finset.prod_ne_zero_iff.mpr hd

theorem rowDen_dvd_common (s : Finset ι) (d : ι → R) {i : ι} (hi : i ∈ s) :
    d i ∣ ∏ j ∈ s, d j := by
  classical
  exact ⟨∏ j ∈ s.erase i, d j, (Finset.mul_prod_erase s d hi).symm⟩

theorem total_row_cost {κ : Type*} (s : Finset ι) (t : Finset κ) (cost : ι → κ → ℝ) (B : ℝ)
    (h : ∀ i ∈ s, (∑ j ∈ t, cost i j) ≤ B) :
    (∑ i ∈ s, ∑ j ∈ t, cost i j) ≤ (s.card : ℝ) * B := by
  calc
    _ ≤ ∑ _i ∈ s, B := Finset.sum_le_sum h
    _ = _ := by simp [nsmul_eq_mul]
end JTShiftDen

namespace Q484.JTShiftTranslate
variable {G ι : Type*} [AddGroup G] [DecidableEq G]

def pulled (t : G) (bad : Finset G) : Finset G := bad.image (fun y => y - t)

theorem mem_pulled {x t : G} {bad : Finset G} : x ∈ pulled t bad ↔ x + t ∈ bad := by
  simp only [pulled, Finset.mem_image, sub_eq_iff_eq_add]
  constructor
  · rintro ⟨y, hy, he⟩
    exact he ▸ hy
  · exact fun h => ⟨_, h, rfl⟩

theorem union_bound (s : Finset ι) (t : ι → G) (bad : ι → Finset G) :
    (s.biUnion fun i => pulled (t i) (bad i)).card ≤ ∑ i ∈ s, (bad i).card := by
  refine Finset.card_biUnion_le.trans (Finset.sum_le_sum ?_)
  intro i _
  exact Finset.card_image_le

theorem exists_good (s : Finset ι) (t : ι → G) (bad : ι → Finset G) (candidates : Finset G)
    (h : (∑ i ∈ s, (bad i).card) < candidates.card) :
    ∃ x ∈ candidates, ∀ i ∈ s, x + t i ∉ bad i := by
  by_contra! hn
  have hs : candidates ⊆ s.biUnion (fun i => pulled (t i) (bad i)) := by
    intro x hx
    obtain ⟨i, hi, hb⟩ := hn x hx
    exact Finset.mem_biUnion.mpr ⟨i, hi, mem_pulled.mpr hb⟩
  exact (not_le.mpr h) ((Finset.card_le_card hs).trans (union_bound s t bad))
end Q484.JTShiftTranslate

namespace JTShiftRare
theorem probability_bound {bad total N n draws g C : ℕ} (ht : 0 < total) (hN : 0 < N)
    (h : bad * N^2 ≤ (n+1)*draws^(g+1)*C*total) :
    (bad : ℝ) / total ≤ ((n:ℝ)+1)*draws^(g+1)*C / (N:ℝ)^2 := by
  apply (div_le_div_iff₀ (by exact_mod_cast ht : (0:ℝ) < total) (by positivity)).2
  exact_mod_cast h

theorem strict_quarter {bad total N n draws g C : ℕ} (ht : 0 < total) (hN : 0 < N)
    (h : bad * N^2 ≤ (n+1)*draws^(g+1)*C*total) (hsize : 4*((n+1)*draws^(g+1)*C) < N^2) :
    (bad : ℝ) / total < 1/4 := by
  refine lt_of_le_of_lt (probability_bound ht hN h) ?_
  apply (div_lt_div_iff₀ (by positivity) (by norm_num)).2
  rw [mul_comm _ (4:ℝ), one_mul]
  exact_mod_cast hsize

theorem quarter_card {bad total N n draws g C : ℕ} (ht : 0 < total) (hN : 0 < N)
    (h : bad * N^2 ≤ (n+1)*draws^(g+1)*C*total) (hsize : 4*((n+1)*draws^(g+1)*C) < N^2) :
    4*bad < total := by
  have hb := (div_lt_div_iff₀ (by exact_mod_cast ht : (0:ℝ) < total) (by norm_num : (0:ℝ) < 4)).1 (strict_quarter ht hN h hsize)
  rw [mul_comm _ (4:ℝ), one_mul] at hb
  exact_mod_cast hb
end JTShiftRare

namespace Q484.JTShiftDispatch
open Finset
theorem dispatch {Row : Type*} {draws : ℕ} (x : Fin draws → Row) (hx : Function.Injective x)
    (bad : Row → Prop) [DecidablePred bad] :
    let rows := univ.map (⟨x, hx⟩ : Fin draws ↪ Row)
    rows.card = draws ∧ (∀ r, r ∈ rows ↔ ∃ i, x i = r) ∧
    (rows.filter bad).card = (univ.filter (fun i => bad (x i))).card := by
  classical
  let e : Fin draws ↪ Row := ⟨x, hx⟩
  change (univ.map e).card = draws ∧ (∀ r, r ∈ univ.map e ↔ ∃ i, x i = r) ∧ ((univ.map e).filter bad).card = _
  refine ⟨by simp, fun r => by simp [e], ?_⟩
  rw [Finset.filter_map, Finset.card_map] <;> rfl
end Q484.JTShiftDispatch

namespace Q484.JSShiftBlock
variable {α ι : Type*} [DecidableEq α]
theorem common_rows (sample : Finset α) (tests : Finset ι) (bad : ι → Finset α) :
    sample.card - (∑ i ∈ tests, (bad i).card) ≤ (sample \ tests.biUnion bad).card := by
  have hp := Finset.card_sdiff_add_card_inter sample (tests.biUnion bad)
  have hi : (sample ∩ tests.biUnion bad).card ≤ (tests.biUnion bad).card :=
    Finset.card_le_card Finset.inter_subset_right
  have hu : (tests.biUnion bad).card ≤ ∑ i ∈ tests, (bad i).card := Finset.card_biUnion_le
  omega

theorem test_rows (sample : Finset α) (tests : Finset ι) (bad : ι → Finset α)
    {i : ι} (hi : i ∈ tests) :
    sample.card - (∑ j ∈ tests, (bad j).card) ≤ (sample \ bad i).card := by
  refine (common_rows sample tests bad).trans (Finset.card_le_card ?_)
  intro x hx
  obtain ⟨hs, hn⟩ := Finset.mem_sdiff.mp hx
  exact Finset.mem_sdiff.mpr ⟨hs, fun h => hn (Finset.mem_biUnion.mpr ⟨i, hi, h⟩)⟩

theorem common_good_row (sample : Finset α) (tests : Finset ι) (bad : ι → Finset α)
    (h : (∑ i ∈ tests, (bad i).card) < sample.card) :
    ∃ x ∈ sample, ∀ i ∈ tests, x ∉ bad i := by
  obtain ⟨x, hx⟩ := Finset.card_pos.mp
    ((Nat.sub_pos_of_lt h).trans_le (common_rows sample tests bad))
  obtain ⟨hs, hn⟩ := Finset.mem_sdiff.mp hx
  exact ⟨x, hs, fun i hi hb => hn (Finset.mem_biUnion.mpr ⟨i, hi, hb⟩)⟩
end Q484.JSShiftBlock
