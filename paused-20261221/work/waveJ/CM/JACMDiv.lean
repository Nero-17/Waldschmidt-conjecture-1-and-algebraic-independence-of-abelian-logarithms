import JZCMDeriv

namespace Q484.JointCrystal

-- Manuscript lines 1952–1953. The t-flow fixes x,y and translates b.
theorem cmJet_hasDerivAt_b {K : Type*} [NontriviallyNormedField K]
    (x y b g : K) (n i j k : ℕ) :
    HasDerivAt (fun t : K => cmJet x y t g n i j k)
      ((k : K) * cmJet x y b g n i j (k - 1)) b := by
  induction n generalizing i j k with
  | zero =>
    simp only [cmJet]
    convert (((hasDerivAt_id' b).pow k).const_mul (x^i * y^j)) using 1 <;>
      ring
  | succ n ih =>
    simp only [cmJet]
    have h := ((((ih (i-1) (j+1) k).const_mul (i : K)).add
      ((ih (i+2) (j-1) k).const_mul ((j : K) * 6))).sub
      ((ih i (j-1) k).const_mul ((j : K) * (g/2)))).add
      ((ih (i+1) j (k-1)).const_mul (k : K))
    convert h using 1 <;> ring

theorem cmJet_mixed_deriv_map {K E : Type*}
    [NontriviallyNormedField K] [NontriviallyNormedField E]
    (σ : K →+* E) (x y b g : K) (n i j k : ℕ) :
    σ (deriv (fun t : K => cmJet x y t g n i j k) b) =
      deriv (fun t : E => cmJet (σ x) (σ y) t (σ g) n i j k) (σ b) := by
  rw [(cmJet_hasDerivAt_b x y b g n i j k).deriv,
      (cmJet_hasDerivAt_b (σ x) (σ y) (σ b) (σ g) n i j k).deriv,
      map_mul, map_natCast, cmJet_map]

end Q484.JointCrystal
