import Q484.Spectral.SJTestN7

namespace Q484.Spectral
open Real Q484.Tensor
open scoped Classical
noncomputable section

def boundary25Vector (d : Bool × ℝ) : ℝ × ℝ :=
  if d.1 then (cos d.2, sin d.2) else (-cos d.2, -sin d.2)

theorem boundary25Vector_unit (d : Bool × ℝ) :
    (boundary25Vector d).1 ^ 2 + (boundary25Vector d).2 ^ 2 = 1 := by
  rcases d with ⟨_|_, θ⟩ <;> simp [boundary25Vector, Real.cos_sq_add_sin_sq]

theorem boundary25Direction_apply (d : Bool × ℝ) (p : ℝ × ℝ) :
    direction d p = p.1 * (boundary25Vector d).1 + p.2 * (boundary25Vector d).2 := by
  rcases d with ⟨_|_, θ⟩ <;> simp [boundary25Vector, proj] <;> ring

theorem boundary25Vector_surj (v : ℝ × ℝ) (hv : v.1 ^ 2 + v.2 ^ 2 = 1) :
    ∃ d : Bool × ℝ, d.2 ∈ Set.Icc (0 : ℝ) Real.pi ∧ boundary25Vector d = v := by
  rcases v with ⟨x,y⟩
  change x ^ 2 + y ^ 2 = 1 at hv
  have hl : -1 ≤ x := by nlinarith [sq_nonneg y, sq_nonneg (x + 1)]
  have hu : x ≤ 1 := by nlinarith [sq_nonneg y, sq_nonneg (x - 1)]
  have hs : 1 - x ^ 2 = y ^ 2 := by linarith
  rcases le_total 0 y with hy | hy
  · refine ⟨(true, arccos x), ⟨arccos_nonneg _, arccos_le_pi _⟩, ?_⟩
    change (cos (arccos x), sin (arccos x)) = (x,y)
    rw [cos_arccos hl hu, sin_arccos, hs, Real.sqrt_sq hy]
  · refine ⟨(false, arccos (-x)), ⟨arccos_nonneg _, arccos_le_pi _⟩, ?_⟩
    have hc : cos (arccos (-x)) = -x := cos_arccos (by linarith) (by linarith)
    have hsin : sin (arccos (-x)) = -y := by
      rw [sin_arccos, neg_sq, hs, Real.sqrt_sq_eq_abs, abs_of_nonpos hy]
    change (-cos (arccos (-x)), -sin (arccos (-x))) = (x,y)
    rw [hc, hsin, neg_neg, neg_neg]

variable {r : ℕ} {J : Type} [Fintype J] (P : ∀ R, J → FixedPorts r R)
    (i : J → Bool × ℝ → Fin r) (R : ℕ)

theorem boundary25Incoming_mem (d : Bool × ℝ) (u : N6Port P R) :
    u ∈ Set.range (n6IncomingPort P i (R := R) d) ↔ u.2.1.val ≠ i u.1 d := by
  constructor
  · rintro ⟨z,rfl⟩
    exact (Finset.mem_erase.mp z.2.1.property).1
  · intro h
    exact ⟨⟨u.1, ⟨u.2.1.val, Finset.mem_erase.mpr ⟨h,u.2.1.property⟩⟩, u.2.2⟩, rfl⟩

theorem boundary25Incoming_eq {d e : Bool × ℝ}
    (h : (fun a => i a d) = fun a => i a e) :
    Set.range (n6IncomingPort P i (R := R) d) =
      Set.range (n6IncomingPort P i (R := R) e) := by
  ext u
  rw [boundary25Incoming_mem, boundary25Incoming_mem]
  have he : i u.1 d = i u.1 e := congrFun h u.1
  rw [he]

theorem boundary25Incoming_chamber {x : Fin r → ℝ × ℝ}
    (hc : ∀ d e, (∀ v ∈ directionWalls x, direction d v ≠ 0) →
      (∀ v ∈ directionWalls x, direction e v ≠ 0) →
      (∀ v ∈ directionWalls x, direction d v < 0 ↔ direction e v < 0) →
      (fun a => i a d) = fun a => i a e)
    {d e : Bool × ℝ} (hd : ∀ v ∈ directionWalls x, direction d v ≠ 0)
    (he : ∀ v ∈ directionWalls x, direction e v ≠ 0)
    (hs : ∀ v ∈ directionWalls x, direction d v < 0 ↔ direction e v < 0) :
    Set.range (n6IncomingPort P i (R := R) d) =
      Set.range (n6IncomingPort P i (R := R) e) :=
  boundary25Incoming_eq P i R (hc d e hd he hs)

end
end Q484.Spectral
