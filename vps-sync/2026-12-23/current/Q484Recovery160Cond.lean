import Q484.Katz.Entry77Jet

namespace Q484.Katz
variable {K : Type} [NormedField K] [CharZero K] [IsUltrametricDist K]

/- The parameters are flexX u a h, flexX_center u a h and flexJetD u a h.
The action equality is definitional for that derivative. -/
theorem recovery160_constant (u a : K) (ha : a ≠ 0) (ha' : a ≠ 1)
    (x : entry77Ring u) (hx : entry77Center u x = a)
    (D : entry77Ring u →+ entry77Ring u)
    (action : ∀ f, (D f).val = entry77D x.val f.val)
    (f : entry77Ring u) (hf : D f = 0) :
    entry77Endpoint u f = entry77Center u f := by
  have ht : x.val * (x.val - 1) ≠ 0 := by
    intro h
    have hz : x * (x - 1) = 0 := Subtype.ext h
    have he := congrArg (entry77Center u) hz
    rw [map_mul, map_sub, map_one, hx, map_zero] at he
    exact mul_ne_zero ha (sub_ne_zero.mpr ha') he
  have hd : entry77D x.val f.val = 0 := by
    rw [← action, hf]
    rfl
  have he : f = algebraMap K (entry77Ring u) (PowerSeries.constantCoeff f.val) :=
    Subtype.ext (entry77_eq_constant ht hd)
  rw [he, AlgHom.commutes, AlgHom.commutes]

/- Apply to the restored two-column frame from the long model.
The scalar equation supplies flatness and the initial triangular frame supplies init. -/
theorem recovery160_wronskian (u a : K) (ha : a ≠ 0) (ha' : a ≠ 1)
    (x : entry77Ring u) (hx : entry77Center u x = a)
    (D : entry77Ring u →+ entry77Ring u)
    (action : ∀ f, (D f).val = entry77D x.val f.val)
    (T : Matrix (Fin 2) (Fin 2) (entry77Ring u))
    (flat : D (T 0 0 * T 1 1 - T 0 1 * T 1 0) = 0)
    (init : (T.map (entry77Center u)).det = 1) :
    (T.map (entry77Endpoint u)).det = 1 := by
  have he := recovery160_constant u a ha ha' x hx D action _ flat
  rw [map_sub, map_mul, map_mul, map_sub, map_mul, map_mul] at he
  simp only [Matrix.det_fin_two, Matrix.map_apply] at init ⊢
  exact he.trans init

end Q484.Katz
