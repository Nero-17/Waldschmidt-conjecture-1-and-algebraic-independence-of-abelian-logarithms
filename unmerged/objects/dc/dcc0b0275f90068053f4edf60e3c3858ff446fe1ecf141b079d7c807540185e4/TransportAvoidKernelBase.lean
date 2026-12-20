import Q484.CrystalFull.TransportAvoidKernelInverse
import Q484.CrystalFull.TransportLiftSquareBall
namespace Q484.Crystal
open WeierstrassCurve IsLocalRing
variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
theorem transport_vertical_map (f : R →+* S) (c : R) :
    (transportVertical c).map f = transportVertical (f c) := by
  ext <;> simp [transportVertical,VariableChange.map,Units.coe_map]

theorem transport_vertical_curve (E : WeierstrassCurve R) (c : R) (f : R →+* S) :
    (transportVertical c • E).map f = transportVertical (f c) • E.map f := by
  rw [← transport_vertical_map,WeierstrassCurve.map_variableChange]

theorem transport_vertical_tower (E : WeierstrassCurve R) (c : R) (f : R →+* S) (g : S →+* T) :
    ((transportVertical c • E).map f).map g =
      transportVertical (g (f c)) • E.map (g.comp f) := by
  rw [WeierstrassCurve.map_map,transport_vertical_curve]
  rfl

theorem transport_vertical_thickening (E : WeierstrassCurve R) (c : R) (I : Ideal R)
    (n m : ℕ) (h : n ≤ m) :
    let q := Ideal.Quotient.mk (I^(m+1))
    let t := Ideal.Quotient.mk (I^(n+1))
    ∃ g : (R ⧸ I^(m+1)) →+* (R ⧸ I^(n+1)), g.comp q = t ∧
      (transportVertical (q c) • E.map q).map g = transportVertical (t c) • E.map t := by
  intro q t
  let g := Ideal.Quotient.factor (Ideal.pow_le_pow_right (I := I) (Nat.succ_le_succ h))
  refine ⟨g,rfl,?_⟩
  rw [← transport_vertical_curve,WeierstrassCurve.map_map]
  exact transport_vertical_curve E c t

theorem transport_vertical_ball {K : Type*} [NormedField K] [IsUltrametricDist K]
    (E : WeierstrassCurve (traceTransportBall K)) (p : traceTransportBall K)
    (hp : 0 < ‖(p : K)‖) (hlt : ‖(p : K)‖ < 1) (z : ResidueField (traceTransportBall K)) :
    ∃ c : traceTransportBall K, residue _ c = z ∧
      (transportVertical c • E).map (traceTransportBall K).subtype =
        transportVertical (c : K) • E.map (traceTransportBall K).subtype ∧
      ∀ n : ℕ, let J := (Ideal.span {p})^(n+1)
        let q := Ideal.Quotient.mk J
        ∃ f : (traceTransportBall K ⧸ J) →+* ResidueField (traceTransportBall K),
        Function.Surjective f ∧ (∀ x, f x = 0 → IsNilpotent x) ∧
        f.comp q = residue _ ∧ f (q c) = z ∧
        (transportVertical (q c) • E.map q).map f = transportVertical z • E.map (residue _) := by
  obtain ⟨c,hc⟩ := residue_surjective z
  refine ⟨c,hc,transport_vertical_curve E c _,fun n => ?_⟩
  intro J q
  obtain ⟨f,hf,sur,nil⟩ := transport_lift_ball K p n hp hlt
  have eq : f.comp q = residue _ := RingHom.ext hf
  refine ⟨f,sur,nil,eq,(hf c).trans hc,?_⟩
  rw [transport_vertical_curve,WeierstrassCurve.map_map,eq,show f (q c) = z from (hf c).trans hc]

#print axioms transport_vertical_ball
end Q484.Crystal
