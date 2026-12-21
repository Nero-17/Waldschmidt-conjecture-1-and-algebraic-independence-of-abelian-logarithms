import JActualNative17V11residue
namespace Q484.Native1421

theorem hpMarkedLog17 {K I J V W : Type} [Field K] [Fintype I] [Fintype J]
    [Group V] [Group W] (p s : ℕ) (hp : p.Prime)
    (u : I → V) (hu : ∀ i, IsOfFinOrder (u i))
    (red : Kˣ →* W) (L : Kˣ → K) (e : K → K)
    (hL : ∀ x y, L (x * y) = L x + L y)
    (deep : Set Kˣ) (hdeep : ∀ x : Kˣ, red x = 1 → x ^ (p ^ s) ∈ deep)
    (hinv : ∀ x ∈ deep, e (L x) = (x : K))
    (y H : ℕ → I → J → K) (v : I → J → Kˣ)
    (hv : ∀ i j, IsOfFinOrder (red (v i j)))
    (hbase : ∀ i j, y 1 i j / H 1 i j = (v i j : K))
    (hzero : ∀ i j, y 0 i j / H 0 i j = 1)
    (hadd : ∀ n i j, y (n+1) i j / H (n+1) i j =
      y n i j / H n i j * (y 1 i j / H 1 i j)) :
    ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ m : ℕ, n₀ ∣ m →
      p ^ s ∣ m ∧ (∀ i, u i ^ m = 1) ∧
      ∀ i j, (v i j) ^ m ∈ deep ∧
        y m i j / H m i j = e ((m : K) * L (v i j)) := by
  obtain ⟨d, hd, hdvd⟩ := residueCommonMultiple17 u (fun i j => red (v i j)) hu hv p 0 hp
  have hpow (x : Kˣ) (m : ℕ) : L (x ^ m) = (m : K) * L x := by
    induction m with
    | zero =>
      have h1 := hL 1 1
      rw [one_mul] at h1
      have hz : L 1 = 0 := by
        exact add_left_cancel (h1.symm.trans (add_zero (L 1)).symm)
      simp [hz]
    | succ m ih => rw [pow_succ, hL, ih, Nat.cast_succ, add_mul, one_mul]
  have hratio (i : I) (j : J) (m : ℕ) :
      y m i j / H m i j = ((v i j ^ m : Kˣ) : K) := by
    induction m with
    | zero => simp [hzero]
    | succ m ih => rw [hadd, hbase, ih, pow_succ, Units.val_mul]
  refine ⟨d * p ^ s, Nat.mul_pos hd (pow_pos hp.pos _), ?_⟩
  rintro m ⟨k,rfl⟩
  have hd' : d ∣ d * p ^ s * k := dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  refine ⟨dvd_mul_of_dvd_left (dvd_mul_left _ _) _, (hdvd _ hd').2.1, ?_⟩
  intro i j
  have hr : red (v i j ^ (d * k)) = 1 := by
    rw [map_pow]
    exact (hdvd _ (dvd_mul_right d k)).2.2 i j
  have hmem := hdeep _ hr
  rw [← pow_mul, show d * k * p ^ s = d * p ^ s * k by ring] at hmem
  refine ⟨hmem, ?_⟩
  rw [hratio, ← hpow, hinv _ hmem]

#print axioms hpMarkedLog17
end Q484.Native1421
