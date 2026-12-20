import Q484.Rank.JointToricRank

namespace Q484.Rank
open Q484.Geometry Q484.Mixed
noncomputable section

/-- All roots of integral powers of u. For u = p this is μ∞ p^ℚ. -/
def muInfinityPowers {G : Type*} [CommGroup G] (u : G) : Subgroup G where
  carrier := {x | ∃ (n : ℕ) (m : ℤ), 0 < n ∧ x ^ n = u ^ m}
  one_mem' := ⟨1, 0, one_pos, by simp⟩
  mul_mem' := by
    rintro x y ⟨a,b,ha,hx⟩ ⟨c,d,hc,hy⟩
    refine ⟨a*c, b*c + d*a, Nat.mul_pos ha hc, ?_⟩
    rw [mul_pow, pow_mul, hx, Nat.mul_comm a c, pow_mul, hy,
      zpow_add, zpow_mul, zpow_mul, zpow_natCast, zpow_natCast]
  inv_mem' := by
    rintro x ⟨a,b,ha,hx⟩
    exact ⟨a,-b,ha,by rw [inv_pow,hx,zpow_neg]⟩

theorem mem_muInfinityPowers {G : Type*} [CommGroup G] (u x : G) :
    x ∈ muInfinityPowers u ↔ ∃ (n : ℕ) (m : ℤ), 0 < n ∧ x ^ n = u ^ m := Iff.rfl

/-- Intersection in the generated group, with neither a logarithm nor a place. -/
def toricIntersection {K : Type*} [Field K] {t : ℕ} (u : Kˣ) (α : Fin t → Kˣ) :
    AddSubgroup (Subgroup.closure (Set.range α)).toAddSubgroup :=
  ((Subgroup.closure (Set.range α)) ⊓ muInfinityPowers u).toAddSubgroup.comap
    (Subgroup.closure (Set.range α)).toAddSubgroup.subtype

def explicitToricRank {K : Type*} [Field K] {t : ℕ} (u : Kˣ) (α : Fin t → Kˣ) : ℕ :=
  Module.finrank ℤ ((Subgroup.closure (Set.range α)).toAddSubgroup ⧸ toricIntersection u α)

variable {K L : Type} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
  [NontriviallyNormedField L] [CharZero L] [CompleteSpace L]
  {p : ℕ} [Fact p.Prime] [NormedAlgebra ℚ_[p] L]
  {embed : K →+* L} {f : Kˣ →* Multiplicative L} {t : ℕ}

theorem toricRestriction_ker_explicit (hnf : NormalizedLog p embed f)
    (u : Kˣ) (hu : (u : K) = p) (α : Fin t → Kˣ) :
    (toricRestriction f α).ker = toricIntersection u α := by
  letI : IsUltrametricDist L := (local_norm p L).1
  ext x
  change f x.val.toMul = 1 ↔ x.val ∈ (Subgroup.closure (Set.range α)).toAddSubgroup ∧
    x.val.toMul ∈ muInfinityPowers u
  rw [and_iff_right x.property, mem_muInfinityPowers, hnf.kill_iff u hu]
  exact ⟨fun ⟨n,hn,m,h⟩ => ⟨n,m,hn,h⟩, fun ⟨n,m,hn,h⟩ => ⟨n,hn,m,h⟩⟩

theorem toricRank_eq_explicit (hnf : NormalizedLog p embed f)
    (u : Kˣ) (hu : (u : K) = p) (α : Fin t → Kˣ) :
    toricRank f α = explicitToricRank u α := by
  unfold toricRank explicitToricRank
  rw [toricRestriction_ker_explicit hnf u hu]

#print axioms toricRank_eq_explicit
end
end Q484.Rank
