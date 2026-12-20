import Q484.SingleCrystal.ChainSigmaTower
import Q484.HeightFull.MarkedUnitSectionLift
namespace Q484.JointCrystal
open Q484.Height Q484.HeightFull Q484.HeightGrid
noncomputable section
variable {F L A B T V G : Type} [Field F] [Field L] [Algebra F L] [Algebra F ℂ]
  [Algebra L ℂ] [IsScalarTower F L ℂ] [AddCommGroup A] [AddCommGroup B]
  [AddCommGroup T] [AddCommGroup V] [AddCommGroup G]
  {S : ℂ → ℂ} {Λ quasi : ℤ × ℤ →+ ℂ}
theorem chainSigmaSectionTower (h : SigmaPeriods S Λ quasi)
    (u : ℂ →+ G) (exactness : ∀ z, u z = 0 ↔ ∃ a, Λ a = z)
    (p : T →+ A) (κ : p.ker ≃+ Additive Fˣ) (s : A → T) (hs : ∀ a, p (s a) = a)
    (P : V →+ B) (k : P.ker ≃+ Additive Lˣ) (r : B → V) (hr : ∀ a, P (r a) = a)
    (e : A →+ B) (tr : T →+ V)
    (sec : ∀ a, tr (s a) = r (e a))
    (ker : ∀ a, tr (κ.symm (Additive.ofMul a)).val =
      (k.symm (Additive.ofMul (Units.map (algebraMap F L).toMonoidHom a))).val)
    (log : A → ℂ) (Log : B → ℂ) (comm : ∀ a, u (Log (e a)) = u (log a))
    (q : A) (Q : B) (mark : u (Log Q) = u (log q))
    (realize : ∀ a b, algebraMap L ℂ ((k ⟨r a + r b - r (a+b), by
      change P _ = 0
      rw [map_sub,map_add,hr,hr,hr,sub_self]⟩).toMul : L) =
      sigmaMultiply S (Log a) (Log b) (Log Q)) (a b : A) :
    algebraMap F ℂ ((κ ⟨s a + s b - s (a+b), by
      change p _ = 0
      rw [map_sub,map_add,hs,hs,hs,sub_self]⟩).toMul : F) =
      sigmaMultiply S (log a) (log b) (log q) := by
  let x : p.ker := ⟨s a + s b - s (a+b), by
    change p _ = 0
    rw [map_sub,map_add,hs,hs,hs,sub_self]⟩
  let y : P.ker := ⟨r (e a) + r (e b) - r (e a + e b), by
    change P _ = 0
    rw [map_sub,map_add,hr,hr,hr,sub_self]⟩
  have eq : tr x.val = y.val := by
    change tr (s a + s b - s (a+b)) = _
    rw [map_sub,map_add,sec,sec,sec,map_add]
  have key := ker (κ x).toMul
  change tr (κ.symm (κ x)).val = _ at key
  rw [AddEquiv.symm_apply_apply,eq] at key
  have eq' : k y = Additive.ofMul (Units.map (algebraMap F L).toMonoidHom (κ x).toMul) :=
    (congrArg k (Subtype.ext key)).trans (k.apply_symm_apply _)
  refine Eq.trans ?_ ((realize (e a) (e b)).trans (h.mult_replace u exactness (comm a) (comm b) mark))
  change algebraMap F ℂ ((κ x).toMul : F) = algebraMap L ℂ ((k y).toMul : L)
  rw [eq']
  exact IsScalarTower.algebraMap_apply F L ℂ _

#print axioms chainSigmaSectionTower
end
end Q484.JointCrystal
