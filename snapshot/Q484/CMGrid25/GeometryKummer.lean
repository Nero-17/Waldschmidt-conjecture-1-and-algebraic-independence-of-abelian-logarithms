import Q484.JointCrystal.CurveIndependent
import Q484.Height.WeierstrassOpen
import Q484.CMGrid25.Geometry

namespace Q484.JointCrystal
open Q484.Geometry Q484.Height WeierstrassCurve.Affine Filter
variable {I K L : Type} [Fintype I] [DecidableEq I] [Field K] [Field L] [Algebra K L]
  [DecidableEq K] [DecidableEq L] (W : WeierstrassCurve.Affine K)
local notation "El" => Point (W.baseChange L)

/-- The arithmetic model W, its geometric comparison receive, and the faithful
CM action on coordinate endomorphisms remain explicit inputs. On identifying
the images of P with the scaled physical points, cm_scaled_characters gives
indep. The complement and relative openness are those of the Bertrand step. -/
theorem cm_bertrand_kummer (P : I → W.Point) (tower : Nat.Primes → ℕ → I → El)
    (start : ∀ l j, l.val • tower l 0 j = weierstrassBasePoint W L (P j))
    (step : ∀ m k i, m.val • tower m (k+1) i = tower m k i)
    (H : AddSubgroup (I → El))
    {C : Type*} [Field C] [CharZero C]
    {A : Type} [AddCommGroup A] [Module C (TensorProduct ℤ ℚ A)]
    (receive : El →+ A)
    (indep : LinearIndependent C (fun i => Q484.Rank.rationalTensor A
      (receive (weierstrassBasePoint W L (P i)))))
    (multiple : ∃ m : ℕ, 0 < m ∧ m • (fun i => weierstrassBasePoint W L (P i)) ∈ H)
    (div : ∀ n : ℕ, 0 < n → Function.Surjective (fun z : El => n • z))
    (maps : AddSubgroup ((I → El) →+ El))
    (proj : ∀ i, detectorProjection i ∈ maps)
    (cm : ∀ f ∈ maps, ∀ i : I, ∃ c : C,
      (∀ z : El, Q484.Rank.rationalTensor A (receive (f (Pi.single i z))) =
        c • Q484.Rank.rationalTensor A (receive z)) ∧
      (c = 0 → ∀ z : El, f (Pi.single i z) = 0))
    (complement : H ≠ ⊤ → ∃ (D : AddSubgroup (I → El)) (n : ℕ)
      (u : (I → El) →+ (H × D)), 0 < n ∧
      (∀ (a : H) (b : D), u ((a : I → El) + (b : I → El)) = n • (a,b)) ∧
      ∀ i : I, ((detectorProjection i).comp H.subtype).comp
        ((AddMonoidHom.fst H D).comp u) ∈ maps)
    (relative : letI : TopologicalSpace El := ⊥
                ∃ V : Set (adelicTate I El), IsOpen V ∧
                  ((adelicKummerMap W L P tower start step).range : Set (adelicTate I El)) =
                    V ∩ {x | ∀ l n, x.val l n ∈ H}) :
    ∀ᶠ l : Nat.Primes in Filter.cofinite,
      ∀ basis : killedBy l.val El ≃+ (ZMod l.val × ZMod l.val),
      Function.Surjective (weierstrassKummer W L l.val basis P (tower l 0) (start l)) := by
  suffices hh : H = ⊤ by
    letI : TopologicalSpace El := ⊥
    obtain ⟨V,hV,he⟩ := relative
    have ho : IsOpen ((adelicKummerMap W L P tower start step).range :
        Set (adelicTate I El)) := by
      rw [he, hh]
      simpa using hV
    filter_upwards [weierstrassKummer_of_open W L P tower start step ho] with l hl
    exact fun basis => hl basis (div l.val l.property.pos)
  by_contra hp
  obtain ⟨D,n,u,hn,hu,hm⟩ := complement hp
  have split := quasiProjection_of_complement H D maps
    (Set.range (fun i : I => (detectorProjection i).comp H.subtype))
    (fun i => ⟨i,rfl⟩) n hn u hu (by rintro _ ⟨i,rfl⟩; exact hm i)
  obtain ⟨f,hf,hne,hkill⟩ := detector_of_quasiProjection H maps proj div (fun _ => split) hp
  choose c hc hz using cm f hf
  have decomp (y : I → El) : (∑ i, Pi.single i (y i)) = y := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  obtain ⟨m,hmpos,hx⟩ := multiple
  have kill := hkill _ hx
  rw [map_nsmul, ← decomp (fun i => weierstrassBasePoint W L (P i)), map_sum] at kill
  have ht := congrArg (Q484.Rank.rationalTensor A) (congrArg receive kill)
  simp only [map_nsmul, map_sum, map_zero, hc] at ht
  rw [← Nat.cast_smul_eq_nsmul C] at ht
  have zero := Fintype.linearIndependent_iff.mp indep c
    ((smul_eq_zero.mp ht).resolve_left (by exact_mod_cast hmpos.ne'))
  apply hne
  apply AddMonoidHom.ext
  intro y
  change f y = 0
  rw [← decomp y, map_sum]
  exact Finset.sum_eq_zero fun i _ => hz i (zero i) _

end Q484.JointCrystal

