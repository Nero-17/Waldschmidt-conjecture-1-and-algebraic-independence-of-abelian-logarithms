import Mathlib

namespace Q484.Height
noncomputable section
variable {K E G : Type} [Field K] [AddCommGroup E] [AddCommGroup G]

/-- The group law is required only off the zero fibre. Thus neither
vertical lines nor a choice of a vector coordinate at infinity occur. -/
theorem slope_associativity (π : E →+ G) (onto : Function.Surjective π)
    (b : E → K) (m : G → G → K) (c : K)
    (law : ∀ a d, π a ≠ 0 → π d ≠ 0 → π a + π d ≠ 0 →
      b (a+d) = b a + b d - (m (π a) (π d) + c))
    {p q s : G} (hp : p ≠ 0) (hq : q ≠ 0) (hs : s ≠ 0)
    (hr : p+q ≠ 0) (hqs : q+s ≠ 0) (hrs : p+q+s ≠ 0) :
    m p q = m q s + m p (q+s) - m (p+q) s := by
  obtain ⟨x,rfl⟩ := onto p
  obtain ⟨y,rfl⟩ := onto q
  obtain ⟨z,rfl⟩ := onto s
  have h₁ := law (x+y) z (by rwa [map_add]) hs (by rwa [map_add])
  have h₂ := law x (y+z) hp (by rwa [map_add]) (by rwa [map_add,← add_assoc])
  rw [map_add,law x y hp hq hr,add_assoc] at h₁
  rw [map_add,law y z hq hs hqs] at h₂
  linear_combination h₁ - h₂

theorem formal_add_outside (H : AddSubgroup G) {p s : G} (hp : p ∈ H) (hs : s ∉ H) :
    p+s ∉ H := by
  intro he
  apply hs
  simpa using H.sub_mem he hp

theorem formal_slope_integral (O : ValuationSubring K) (H : AddSubgroup G)
    (π : E →+ G) (onto : Function.Surjective π)
    (b : E → K) (m : G → G → K) (r : G → K) (c : K)
    (law : ∀ a d, π a ≠ 0 → π d ≠ 0 → π a + π d ≠ 0 →
      b (a+d) = b a + b d - (m (π a) (π d) + c))
    (mixed : ∀ p ∈ H, p ≠ 0 → ∀ s ∉ H, m p s - r p ∈ O)
    {s : G} (hs : s ∉ H) {p q : G} (hp : p ∈ H) (hq : q ∈ H)
    (np : p ≠ 0) (nq : q ≠ 0) (nr : p+q ≠ 0) :
    m p q - r p - r q + r (p+q) ∈ O := by
  have hr := H.add_mem hp hq
  have hqs := formal_add_outside H hq hs
  have nz {a : G} (ha : a ∉ H) : a ≠ 0 := fun e => ha (e ▸ H.zero_mem)
  have e := slope_associativity π onto b m c law np nq (nz hs) nr
    (nz hqs) (nz (formal_add_outside H hr hs))
  rw [e]
  change _ ∈ O.toSubring
  convert O.toSubring.sub_mem (O.toSubring.add_mem (mixed q hq nq s hs) (mixed p hp np _ hqs))
    (mixed _ hr nr s hs) using 1
  ring

theorem outside_of_torsion (H : AddSubgroup G) (n : ℕ)
    (free : ∀ a ∈ H, n • a = 0 → a = 0) {s : G} (hs : s ≠ 0) (torsion : n • s = 0) :
    s ∉ H := fun h => hs (free s h torsion)

theorem formal_slope_descend {F G' : Type} [Field F] [AddCommGroup G']
    (O : ValuationSubring K) (V : ValuationSubring F) (ι : K →+* F)
    (lies : ∀ x, ι x ∈ V ↔ x ∈ O) (j : G →+ G') (inj : Function.Injective j)
    (H : AddSubgroup G') (π : E →+ G') (onto : Function.Surjective π)
    (b : E → F) (m : G' → G' → F) (r : G' → F) (c : F)
    (law : ∀ a d, π a ≠ 0 → π d ≠ 0 → π a + π d ≠ 0 →
      b (a+d) = b a + b d - (m (π a) (π d) + c))
    (mixed : ∀ p ∈ H, p ≠ 0 → ∀ s ∉ H, m p s - r p ∈ V)
    {s : G'} (hs : s ∉ H) (m₀ : G → G → K) (r₀ : G → K)
    (hm : ∀ p q, ι (m₀ p q) = m (j p) (j q)) (hr : ∀ p, ι (r₀ p) = r (j p))
    {p q : G} (hp : j p ∈ H) (hq : j q ∈ H)
    (np : p ≠ 0) (nq : q ≠ 0) (nr : p+q ≠ 0) :
    m₀ p q - r₀ p - r₀ q + r₀ (p+q) ∈ O := by
  rw [← lies,map_add,map_sub,map_sub,hm,hr,hr,hr,map_add]
  have nz {x : G} : x ≠ 0 → j x ≠ 0 := (map_ne_zero_iff j inj).mpr
  exact formal_slope_integral V H π onto b m r c law mixed hs hp hq (nz np) (nz nq)
    (by rw [← map_add]; exact nz nr)

end
end Q484.Height
