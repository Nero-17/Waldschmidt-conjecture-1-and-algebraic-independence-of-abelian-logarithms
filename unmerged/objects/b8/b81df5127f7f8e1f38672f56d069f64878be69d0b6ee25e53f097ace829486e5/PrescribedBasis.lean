import Q484.Height.FibreChange
import Q484.Height.FibreRealization
import Q484.Height.PureTorsion
import Q484.Height.MarkedKummer

namespace Q484.Height
variable {I A B T L E : Type} [LinearOrder I] [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup T] [Field L] [AddCommGroup E]
    {H : PairIndex I → Type} [∀ j, AddCommGroup (H j)]
    (p : ∀ j, H j →+ B) (e : T ≃+ fibreGroup p) (N : ℕ)
    (identify : B ≃+ A) (β : killedBy N B ≃+ ZMod N × ZMod N)
    (betti : killedBy N A ≃+ ZMod N × ZMod N)
    (ζ : killedBy N (Additive Lˣ) ≃+ ZMod N)
    (inc : ∀ j, Additive Lˣ →+ H j)
    (hex : ∀ j y, identify (p j y) = 0 ↔ ∃ z, inc j z = y)

theorem prescribed_product_compatible
    (line : ∀ j, ((ZMod N × ZMod N) × ZMod N) ≃+ killedBy N (H j))
    (hline : ∀ j m, (line j (0,m)).val = inc j (ζ.symm m).val)
    (hβ : ∀ a, identify (β.symm a).val = (betti.symm a).val)
    (basis : killedBy N T ≃+ TorsionCoords I N)
    (row : ∀ x i, (e (basis.symm x).val).val.1 i = (β.symm (x.1 i)).val)
    (col : ∀ x j, (e (basis.symm x).val).val.2 j = (line j (x.1 j.val.1,x.2 j)).val) :
    let π := fun j => identify.toAddMonoidHom.comp (p j)
    let φ := e.trans (fibreChange identify p)
    (∀ z, (basis z).1 = coordinateKilledBy N I betti
      (torsionProjection N (realizedProjection π φ) z)) ∧
    ∀ w, basis (torsionProjection N (realizedInjection π inc hex φ) w) =
      (0,coordinateKilledBy N (PairIndex I) ζ w) := by
  intro π φ
  constructor
  · intro z
    funext i
    apply betti.symm.injective
    change betti.symm _ = betti.symm (betti _)
    rw [AddEquiv.symm_apply_apply]
    apply Subtype.ext
    change (betti.symm ((basis z).1 i)).val = identify ((e z.val).val.1 i)
    rw [← hβ,← row,AddEquiv.symm_apply_apply]
  · intro w
    apply basis.symm.injective
    rw [AddEquiv.symm_apply_apply]
    apply Subtype.ext
    apply φ.injective
    change φ (φ.symm (fibreInjection π inc hex w.val)) = _
    rw [AddEquiv.apply_symm_apply]
    apply Subtype.ext
    apply Prod.ext
    · funext i
      change (0 : A) = identify ((e _).val.1 i)
      rw [row]
      exact ((hβ 0).trans (congrArg Subtype.val (map_zero betti.symm))).symm
    · funext j
      change inc j (w.val j) = (e _).val.2 j
      rw [col]
      change inc j (w.val j) = (line j (0,ζ _)).val
      rw [hline,AddEquiv.symm_apply_apply]

theorem prescribed_basis_descent {U V : Type} [AddCommGroup U] [AddCommGroup V]
    (j : E →+ T) (hj : Function.Bijective (torsionProjection N j))
    (i : U →+ T) (π : T →+ V)
    (tor : killedBy N U ≃+ (PairIndex I → ZMod N))
    (ab : killedBy N V ≃+ (I → ZMod N × ZMod N))
    (basis : killedBy N T ≃+ TorsionCoords I N)
    (hb : ∀ z, (basis z).1 = ab (torsionProjection N π z))
    (ht : ∀ w, basis (torsionProjection N i w) = (0,tor w)) :
    let b := (AddEquiv.ofBijective (torsionProjection N j) hj).trans basis
    (∀ z, (b z).1 = ab (torsionProjection N π (torsionProjection N j z))) ∧
    (∀ z w, torsionProjection N j z = torsionProjection N i w → (b z).2 = tor w) := by
  exact ⟨fun z => hb _,fun z w h => congrArg Prod.snd ((congrArg basis h).trans (ht w))⟩

end Q484.Height
