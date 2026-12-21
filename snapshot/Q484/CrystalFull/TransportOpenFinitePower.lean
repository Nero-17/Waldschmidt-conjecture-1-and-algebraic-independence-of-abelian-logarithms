import Q484.CrystalFull.TransportOpenFiniteSpan
namespace Q484.Crystal
open Filter
variable (O : Type*) [CommRing O] {M : Type*} [CommRing M] [Algebra O M]
  (x y : M)
set_option maxHeartbeats 800000

lemma openBound_Y (n : ℕ) : y ^ n ∈ openBound O x y n := by
  simpa using openBound_monom O x y (n:=n) (i:=0) (j:=n) (by omega)

lemma openBound_clear (a u w : M)
    (ha : ∀ n : ℕ, a ^ n ∈ openBound O x y n)
    (hu : a*u ∈ openBound O x y 1) (hw : a*w ∈ openBound O x y 1)
    (z : M) (hz : z ∈ Algebra.adjoin O ({u,w} : Set M)) :
    ∀ᶠ n : ℕ in atTop, a^n*z ∈ openBound O x y n := by
  have aux : ∃ n : ℕ, a^n*z ∈ openBound O x y n := by
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hz
    · intro t ht
      rcases Set.mem_insert_iff.mp ht with rfl|h
      · exact ⟨1,by rw [pow_one]; exact hu⟩
      obtain rfl := Set.mem_singleton_iff.mp h
      exact ⟨1,by rw [pow_one]; exact hw⟩
    · intro c
      refine ⟨0,?_⟩
      rw [pow_zero,one_mul]
      simpa [Algebra.smul_def] using (openBound O x y 0).smul_mem c (openBound_one O x y 0)
    · rintro b c _ _ ⟨i,hi⟩ ⟨j,hj⟩
      refine ⟨i+j,?_⟩
      rw [mul_add,pow_add,mul_assoc (a^i) (a^j) c, mul_comm (a^i) (a^j),mul_assoc]
      apply Submodule.add_mem
      · rw [add_comm i]
        exact openBound_mul O x y (ha j) hi
      exact openBound_mul O x y (ha i) hj
    · rintro b c _ _ ⟨i,hi⟩ ⟨j,hj⟩
      refine ⟨i+j,?_⟩
      rw [pow_add,mul_mul_mul_comm]
      exact openBound_mul O x y hi hj
  obtain ⟨i,hi⟩ := aux
  filter_upwards [eventually_ge_atTop i] with n hn
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [add_comm,pow_add,mul_assoc]
  exact openBound_mul O x y (ha j) hi

lemma openBound_eventual (z : M) (hz : z ∈ Algebra.adjoin O ({x,y} : Set M)) :
    ∀ᶠ n : ℕ in atTop, z ∈ openBound O x y n := by
  have h := openBound_clear O x y 1 x y
    (by intro n; rw [one_pow]; exact openBound_one O x y n)
    (by simpa using openBound_monom O x y (n:=1) (i:=1) (j:=0) (by omega))
    (by simpa using openBound_Y O x y 1) z hz
  simpa using h

lemma openBound_map {A : Type*} [CommRing A] [Algebra O A] (f : M →ₐ[O] A)
    {n : ℕ} {z : M} (hz : z ∈ openBound O x y n) : f z ∈ openBound O (f x) (f y) n := by
  induction hz using Submodule.span_induction with
  | mem b h =>
    obtain ⟨i,j,hij,rfl⟩ := h
    rw [map_mul,map_pow,map_pow]
    exact openBound_monom O _ _ hij
  | zero => simp
  | add b c _ _ h k => rw [map_add]; exact Submodule.add_mem _ h k
  | smul r b _ h => rw [map_smul]; exact Submodule.smul_mem _ _ h

lemma openBound_lift {A : Type*} [CommRing A] [Algebra O A] (f : M →ₐ[O] A)
    (hf : Function.Injective f) {n : ℕ} {z : M}
    (hz : f z ∈ openBound O (f x) (f y) n) : z ∈ openBound O x y n := by
  have le : openBound O (f x) (f y) n ≤ (openBound O x y n).map f.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro b ⟨i,j,hij,rfl⟩
    exact ⟨_,openBound_monom O x y hij,by simp⟩
  obtain ⟨a,ha,he⟩ := le hz
  rwa [← hf he]

end Q484.Crystal
