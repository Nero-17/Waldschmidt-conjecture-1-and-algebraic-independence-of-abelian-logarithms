import Q484.HeightComplex.PrincipalFW
import Q484.HeightComplex.FrameChart

noncomputable section
namespace Q484.Height.FW
open MvPolynomial Q484.Smooth
open scoped Classical
variable {I : Type} {K : I → Type}

/-- Only the three elliptic coordinates enter the seed polynomials. -/
structure SeedChart (P : Periods) (E : MarkedProjection.EllipticChart K)
    (i : I) (S : Finset ℂ) (z : ℂ) (v : Unit × MarkedProjection.P K → ℂ) : Prop where
  x : v (MarkedProjection.w K i) = wp P z
  y : v (MarkedProjection.w' K i) = E.Y z
  inverse : ∀ j, v (MarkedProjection.inv K i j) = (wp P z - E.X (E.q i j))⁻¹
  simple : ∀ u ∈ S, u ≠ 0 → zeta P (z-u) - zeta P z + zeta P u =
    (E.Y z + E.Y u) / (2 * (wp P z - E.X u))
  double : ∀ u ∈ S, u ≠ 0 → wp P (z-u) =
    ((E.Y z + E.Y u) / (2 * (wp P z - E.X u)))^2 - wp P z - E.X u

private theorem seed_at_pole (P : Periods) (E : MarkedProjection.EllipticChart K)
    (i : I) (S : Finset ℂ)
    (cover : ∀ u ∈ S, u ≠ 0 → ∃ j, u = E.q i j ∨ u = -E.q i j)
    (evenX : ∀ j, E.X (-E.q i j) = E.X (E.q i j)) (u : ↥S) :
    ∃ f : Bool → MvPolynomial (Unit × MarkedProjection.P K) ℂ,
      ∀ z v, SeedChart P E i S z v →
        (u.val ≠ 0 → eval v (f false) = seed P (some (u.val,0)) z) ∧
        ∀ n : ℕ, eval v (f true) = seed P (some (u.val,n+1)) z := by
  by_cases h : u.val = 0
  · refine ⟨fun _ => X (MarkedProjection.w K i), ?_⟩
    intro z v hv
    exact ⟨fun hn => (hn h).elim, fun n => by simp [seed,h,hv.x]⟩
  obtain ⟨j,hj⟩ := cover u.val u.property h
  have he : E.X u.val = E.X (E.q i j) := by
    rcases hj with hj | hj
    · rw [hj]
    · rw [hj,evenX]
  refine ⟨fun b => if b then doubleShift (MarkedProjection.w K i)
      (MarkedProjection.w' K i) (MarkedProjection.inv K i j) (E.X u.val) (E.Y u.val)
    else simpleShift (MarkedProjection.w' K i) (MarkedProjection.inv K i j) (E.Y u.val), ?_⟩
  intro z v hv
  obtain ⟨hs,hd⟩ := shift_values (MarkedProjection.w K i) (MarkedProjection.w' K i)
    (MarkedProjection.inv K i j) (E.X u.val) (E.Y u.val) v
    (by rw [hv.inverse,hv.x,he])
  rw [hv.x,hv.y] at hs hd
  exact ⟨fun _ => hs.trans (hv.simple u.val u.property h).symm,
    fun _ => hd.trans (hv.double u.val u.property h).symm⟩

set_option maxHeartbeats 1200000 in
/-- The finite list of polynomials is chosen before the truncation
length and all local paths. Positive derivative orders use one seed. -/
theorem seed_polynomials (P : Periods) (E : MarkedProjection.EllipticChart K)
    (i : I) (S : Finset ℂ)
    (cover : ∀ u ∈ S, u ≠ 0 → ∃ j, u = E.q i j ∨ u = -E.q i j)
    (evenX : ∀ j, E.X (-E.q i j) = E.X (E.q i j)) :
    ∃ (p : Index → MvPolynomial (Unit × MarkedProjection.P K) ℂ) (d₀ : ℕ) (h : ℝ),
      0 ≤ h ∧ (∀ M, ∀ k ∈ terms S M, (p k).totalDegree ≤ d₀) ∧
      (∀ M, ∀ k ∈ terms S M, simplexMass (p k) ≤ h) ∧
      ∀ z v, SeedChart P E i S z v → ∀ M, ∀ k ∈ terms S M, eval v (p k) = seed P k z := by
  choose f hf using seed_at_pole P E i S cover evenX
  let F : Option (↥S × Bool) → MvPolynomial (Unit × MarkedProjection.P K) ℂ
    | none => 1
    | some (u,b) => f u b
  let code : Index → Option (↥S × Bool)
    | none => none
    | some (u,n) => if hu : u ∈ S then some (⟨u,hu⟩, decide (n ≠ 0)) else none
  refine ⟨fun k => F (code k), ∑ a, (F a).totalDegree, ∑ a, simplexMass (F a),
    Finset.sum_nonneg (fun a _ => simplexMass_nonneg _), ?_, ?_, ?_⟩
  · intro M k _
    exact Finset.single_le_sum (f := fun a => (F a).totalDegree)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ (code k))
  · intro M k _
    exact Finset.single_le_sum (f := fun a => simplexMass (F a))
      (fun _ _ => simplexMass_nonneg _) (Finset.mem_univ (code k))
  intro z v hv M k hk
  rcases k with _ | ⟨u,n⟩
  · simp [code,F,seed]
  have hu : u ∈ S := by simp [terms] at hk; grind
  have h := hf ⟨u,hu⟩ z v hv
  cases n with
  | zero =>
    have hne : u ≠ 0 := by simp [terms] at hk; grind
    simpa [code,F,hu] using h.1 hne
  | succ n => simpa [code,F,hu] using h.2 n

#print axioms seed_polynomials
end Q484.Height.FW
