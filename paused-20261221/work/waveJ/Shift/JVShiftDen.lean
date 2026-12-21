import JTShiftCollected2

open scoped BigOperators Classical

namespace JTShiftDen
variable {ρ R : Type*} [CommRing R] [IsDomain R]

noncomputable def rowQuotient (rows : Finset ρ) (b : ρ → R) (D : R)
    (h : ∀ r ∈ rows, b r ∣ D) (r : ρ) : R :=
  if hr : r ∈ rows then Classical.choose (h r hr) else 0

lemma rowQuotient_spec (rows : Finset ρ) (b : ρ → R) (D : R)
    (h : ∀ r ∈ rows, b r ∣ D) {r : ρ} (hr : r ∈ rows) :
    D = b r * rowQuotient rows b D h r := by
  simpa only [rowQuotient, dif_pos hr] using (Classical.choose_spec (h r hr))

lemma rowQuotient_ne_zero (rows : Finset ρ) (b : ρ → R) (D : R)
    (h : ∀ r ∈ rows, b r ∣ D) (hD : D ≠ 0) {r : ρ} (hr : r ∈ rows) :
    rowQuotient rows b D h r ≠ 0 := by
  intro hz
  apply hD
  exact (rowQuotient_spec rows b D h hr).trans (by rw [hz, mul_zero])

lemma clear_homogeneous_rows_iff {κ : Type*}
    (rows : Finset ρ) (t : Finset κ) (b : ρ → R) (D : R)
    (h : ∀ r ∈ rows, b r ∣ D) (hD : D ≠ 0)
    (a : ρ → κ → R) (x : κ → R) :
    (∀ r ∈ rows, (∑ j ∈ t, (rowQuotient rows b D h r * a r j) * x j) = 0) ↔
    (∀ r ∈ rows, (∑ j ∈ t, a r j * x j) = 0) := by
  refine forall_congr' fun r => forall_congr' fun hr => ?_
  simp only [mul_assoc, ← Finset.mul_sum]
  rw [mul_eq_zero, or_iff_right (rowQuotient_ne_zero rows b D h hD hr)]
end JTShiftDen

namespace Q484.JTShiftHom
open JTShiftDen
variable {K ι τ ρ σ : Type*} [Field K] [Fintype ι]
variable (rows : Finset ρ) (terms : σ → Finset τ) (a : σ → τ → K)
    (e : σ → τ → ι → ℕ) (d : σ → ℕ)
    (hd : ∀ s, ∀ t ∈ terms s, ∑ i, e s t i = d s)
    (x : ρ → ι → K)

include hd
lemma joint_same_rows (u : ρ → K) (hu : ∀ r ∈ rows, u r ≠ 0) :
    rows.filter (fun r => ∀ s,
      test (terms s) (a s) (e s) (fun i => u r * x r i) = 0) =
    rows.filter (fun r => ∀ s,
      test (terms s) (a s) (e s) (x r) = 0) := by
  apply Finset.filter_congr
  intro r hr
  exact forall_congr' fun s =>
    scale_zero (terms s) (a s) (e s) (d s) (hd s) (x r) (u r) (hu r hr)

lemma joint_same_card (u : ρ → K) (hu : ∀ r ∈ rows, u r ≠ 0) :
    (rows.filter (fun r => ∀ s,
      test (terms s) (a s) (e s) (fun i => u r * x r i) = 0)).card =
    (rows.filter (fun r => ∀ s,
      test (terms s) (a s) (e s) (x r) = 0)).card :=
  congrArg Finset.card (joint_same_rows rows terms a e d hd x u hu)

lemma joint_product_den_rows (b : ρ → K) (hb : ∀ r ∈ rows, b r ≠ 0) :
    ∃ u : ρ → K, (∀ r ∈ rows, (∏ j ∈ rows, b j) = b r * u r) ∧
      (∀ r ∈ rows, u r ≠ 0) ∧
      rows.filter (fun r => ∀ s,
        test (terms s) (a s) (e s) (fun i => u r * x r i) = 0) =
      rows.filter (fun r => ∀ s, test (terms s) (a s) (e s) (x r) = 0) := by
  have h : ∀ r ∈ rows, b r ∣ ∏ j ∈ rows, b j :=
    fun _ hr => rowDen_dvd_common rows b hr
  have hu : ∀ r ∈ rows, rowQuotient rows b (∏ j ∈ rows, b j) h r ≠ 0 :=
    fun _ hr => rowQuotient_ne_zero rows b _ h (commonDen_ne_zero rows b hb) hr
  exact ⟨rowQuotient rows b _ h, fun _ hr => rowQuotient_spec rows b _ h hr,
    hu, joint_same_rows rows terms a e d hd x _ hu⟩
end Q484.JTShiftHom
