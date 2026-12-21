import JUGeoFiber

namespace Q484.Main

variable {ι σ S : Type*} [CommRing S]

/-- On a chart where the two projective tuples are proportional,
all minors restrict to zero on the scheme-theoretic fibre. -/
theorem geo_minor_zero_of_proportional (X Z : ι → S) (J : Ideal S)
    (h : ∃ r : S ⧸ J, ∀ k, Ideal.Quotient.mk J (Z k) = r * Ideal.Quotient.mk J (X k))
    (i j : ι) :
    Ideal.Quotient.mk J (X i * Z j - X j * Z i) = 0 := by
  obtain ⟨r, hr⟩ := h
  rw [map_sub, map_mul, map_mul, hr j, hr i]
  ring

theorem geo_minor_sum_of_proportional_fibre [Fintype σ]
    (X Z : ι → S) (Y Y₀ : σ → S)
    (h : ∃ r : S ⧸ Ideal.span (Set.range fun k => Y k - Y₀ k), ∀ k,
      Ideal.Quotient.mk (Ideal.span (Set.range fun t => Y t - Y₀ t)) (Z k) =
        r * Ideal.Quotient.mk (Ideal.span (Set.range fun t => Y t - Y₀ t)) (X k))
    (i j : ι) :
    ∃ c : σ → S, X i * Z j - X j * Z i = ∑ k, c k * (Y k - Y₀ k) :=
  geo_minor_sum_of_fibre X Z Y Y₀ i j
    (geo_minor_zero_of_proportional X Z _ h i j)

#print axioms geo_minor_sum_of_proportional_fibre
end Q484.Main
