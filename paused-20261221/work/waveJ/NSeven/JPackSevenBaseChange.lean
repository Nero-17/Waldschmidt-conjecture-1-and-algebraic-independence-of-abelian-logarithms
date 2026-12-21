import JPackSevenFlatClosure
import JPackSevenModelMap
namespace Q484.PackSeven
open Q484.Main

theorem flat_model_base_change {O R S : Type*} [CommRing O] [IsDedekindDomain O]
    [CommRing R] [Algebra O R] [CommRing S] (π : O) (g : R) (f : R →+* S)
    (hfac : ∀ b : O, b ≠ 0 → ∃ u : Oˣ, ∃ n : ℕ, b = (u : O) * π ^ n)
    {k : ℕ} (q : Fin k → R)
    (hq : ∀ l, q l ∈ Ideal.comap (algebraMap R (Localization.Away (algebraMap O R π)))
      (Ideal.map (algebraMap R (Localization.Away (algebraMap O R π)))
        (Ideal.span (Set.range (fun _ : Unit => g))))) :
    Module.Flat O (R ⧸ JPGeoSatIdeal (algebraMap O R π)
      (Ideal.span (Set.range (fun _ : Unit => g)))) ∧
    ∀ l, f (q l) ∈ JPGeoSatIdeal (f (algebraMap O R π))
      (Ideal.span (Set.range (fun _ : Unit => f g))) := by
  constructor
  · rw [JPGeoSatIdeal_eq_comap_map]
    exact flat_hyperplane_closure π g hfac
  · intro l
    apply saturated_principal_map f (algebraMap O R π) g
    rw [JPGeoSatIdeal_eq_comap_map]
    exact hq l

theorem model_max_spec {k : ℕ} (v : Fin (k+1) → ℝ) (hv : ∀ l, 0 ≤ v l) (D : ℝ)
    (hD : D = Finset.univ.sup' Finset.univ_nonempty v) :
    0 ≤ D ∧ (∃ l, 1 * D ≤ v l) ∧ ∀ l, v l ≤ 1 * D := by
  obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty v
  rw [one_mul, hD]
  refine ⟨(hv 0).trans (Finset.le_sup' v (Finset.mem_univ 0)), ⟨i,hi.le⟩, ?_⟩
  intro l
  exact Finset.le_sup' v (Finset.mem_univ l)

end Q484.PackSeven
