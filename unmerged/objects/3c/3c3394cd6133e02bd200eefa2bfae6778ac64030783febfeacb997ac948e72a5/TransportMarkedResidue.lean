import Q484.Crystal.TraceChangeResidue
import Q484.CrystalFull.TransportActualMarked
namespace Q484.Crystal
open WeierstrassCurve WeierstrassCurve.Affine
variable {B L k : Type*} [CommRing B] [Field L] [Field k] [DecidableEq L] [DecidableEq k]
set_option maxHeartbeats 2300000

theorem transport_marked_residue (i : B →+* L) (r : B →+* k) (inj : Function.Injective i)
    (W E : WeierstrassCurve L) (D Y : WeierstrassCurve k)
    (v : VariableChange B) (e : W.toAffine.Point ≃+ E.toAffine.Point)
    (m : D.toAffine.Point ≃+ Y.toAffine.Point)
    (he : ∀ x : W.toAffine.Point, x ≠ 0 →
      affineCoords E.toAffine (e x) false = traceChangeX (v.map i) (affineCoords W.toAffine x false) ∧
      affineCoords E.toAffine (e x) true = traceChangeY (v.map i) (affineCoords W.toAffine x false)
        (affineCoords W.toAffine x true))
    (hm : ∀ x : D.toAffine.Point, x ≠ 0 →
      affineCoords Y.toAffine (m x) false = traceChangeX (v.map r) (affineCoords D.toAffine x false) ∧
      affineCoords Y.toAffine (m x) true = traceChangeY (v.map r) (affineCoords D.toAffine x false)
        (affineCoords D.toAffine x true))
    (red : W.toAffine.Point →+ D.toAffine.Point)
    (hred : TracePointResidue i r W D red) :
    TracePointResidue i r E Y ((m.toAddMonoidHom.comp red).comp e.symm.toAddMonoidHom) := by
  have aux (x y : L) (h : E.toAffine.Nonsingular x y) :
      ∃ a b : L, ∃ u : W.toAffine.Nonsingular a b, e.symm (.some x y h) = .some a b u ∧
        x = traceChangeX (v.map i) a ∧ y = traceChangeY (v.map i) a b := by
    cases hq : e.symm (.some x y h) with
    | zero =>
      have hn := congrArg e hq
      change e (e.symm (.some x y h)) = e 0 at hn
      rw [e.apply_symm_apply,map_zero] at hn
      cases hn
    | some a b u =>
      have hc := he (.some a b u) (by intro z; cases z)
      rw [← hq,e.apply_symm_apply] at hc
      exact ⟨a,b,u,rfl,by rw [hq] at hc; exact hc⟩
  constructor
  · exact map_zero ((m.toAddMonoidHom.comp red).comp e.symm.toAddMonoidHom)
  · intro x y h hn
    obtain ⟨a,b,u,eq,hx,hy⟩ := aux x y h
    rw [hx,hy] at hn
    have na := mt (trace_change_integral_iff i v a b).mpr hn
    change m (red (e.symm (.some x y h))) = 0
    rw [eq,hred.nonintegral a b u na]
    exact map_zero m
  · intro x y h
    obtain ⟨a,b,u,eq,hx,hy⟩ := aux _ _ h
    obtain ⟨c,d,hc,hd⟩ := (trace_change_integral_iff i v a b).mp ⟨x,y,hx,hy⟩
    subst a
    subst b
    obtain ⟨t,ht⟩ := hred.integral c d u
    have xn : x = (↑(v.u⁻¹) : B)^2 * (c-v.r) := by
      apply inj
      rw [hx,map_mul,map_pow,map_sub]
      rfl
    have yn : y = (↑(v.u⁻¹) : B)^3 * (d-v.s*(c-v.r)-v.t) := by
      apply inj
      simp only [hy,map_mul,map_pow,map_sub]
      rfl
    have rx : r x = traceChangeX (v.map r) (r c) := by
      rw [xn,map_mul,map_pow,map_sub]
      rfl
    have ry : r y = traceChangeY (v.map r) (r c) (r d) := by
      simp only [yn,map_mul,map_pow,map_sub]
      rfl
    change ∃ z, m (red (e.symm (.some _ _ h))) = .some (r x) (r y) z
    rw [eq,ht]
    have hs := hm (.some _ _ t) (by intro z; cases z)
    cases hz : m (.some _ _ t) with
    | zero =>
      have hn := m.injective (hz.trans (map_zero m).symm)
      cases hn
    | some l n z =>
      rw [hz] at hs
      have h₁ : l = r x := hs.1.trans rx.symm
      have h₂ : n = r y := hs.2.trans ry.symm
      subst l
      subst n
      exact ⟨z,rfl⟩
#print axioms transport_marked_residue
theorem transport_marked_powers (i : B →+* L) (r : B →+* k) (inj : Function.Injective i)
    (W E : WeierstrassCurve L) (D Y : WeierstrassCurve k)
    (v : VariableChange B) (e : W.toAffine.Point ≃+ E.toAffine.Point)
    (m : D.toAffine.Point ≃+ Y.toAffine.Point)
    (he : ∀ x : W.toAffine.Point, x ≠ 0 →
      affineCoords E.toAffine (e x) false = traceChangeX (v.map i) (affineCoords W.toAffine x false) ∧
      affineCoords E.toAffine (e x) true = traceChangeY (v.map i) (affineCoords W.toAffine x false)
        (affineCoords W.toAffine x true))
    (hm : ∀ x : D.toAffine.Point, x ≠ 0 →
      affineCoords Y.toAffine (m x) false = traceChangeX (v.map r) (affineCoords D.toAffine x false) ∧
      affineCoords Y.toAffine (m x) true = traceChangeY (v.map r) (affineCoords D.toAffine x false)
        (affineCoords D.toAffine x true))
    (red : W.toAffine.Point →+ D.toAffine.Point)
    (hred : TracePointResidue i r W D red)
    (surj : Function.Surjective red)
    (a : AddMonoid.End W.toAffine.Point) (b : AddMonoid.End E.toAffine.Point)
    (β : AddMonoid.End Y.toAffine.Point)
    (comm : ∀ x, e (a x) = b (e x))
    (pow : ∀ n : ℕ, ∀ x, m (red ((a ^ n) x)) = (β ^ n) (m (red x))) :
    ∃ ρ : E.toAffine.Point →+ Y.toAffine.Point, Function.Surjective ρ ∧
      TracePointResidue i r E Y ρ ∧ (∀ x, ρ (e x) = m (red x)) ∧
      ∀ n : ℕ, ∀ x, ρ ((b ^ n) x) = (β ^ n) (ρ x) := by
  let ρ := (m.toAddMonoidHom.comp red).comp e.symm.toAddMonoidHom
  have hρ (x) : ρ (e x) = m (red x) := by
    change m (red (e.symm (e x))) = _
    rw [e.symm_apply_apply]
  refine ⟨ρ,m.surjective.comp (surj.comp e.symm.surjective),
    transport_marked_residue i r inj W E D Y v e m he hm red hred,hρ,?_⟩
  intro n x
  obtain ⟨y,rfl⟩ := e.surjective x
  have h (l : ℕ) : e ((a ^ l) y) = (b ^ l) (e y) := by
    induction l with
    | zero => rw [pow_zero,pow_zero]; rfl
    | succ l ih =>
      rw [pow_succ',pow_succ']
      change e (a ((a ^ l) y)) = b ((b ^ l) (e y))
      rw [comm,ih]
  rw [← h,hρ,hρ,pow]
#print axioms transport_marked_powers
end Q484.Crystal
