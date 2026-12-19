import Q484.HeightComplex.PoleOrbit
import Q484.HeightFull.GridPeriodLog

namespace Q484.Height
open Q484.Crystal Q484.Mixed MarkedProjection ComplexFactor
noncomputable section
set_option maxHeartbeats 1600000
variable {U H T I : Type} [AddCommGroup U] [AddCommGroup H] [AddCommGroup T]
  [LinearOrder I] {N n : ℕ} [NeZero N]
  (q : U) (basis : killedBy N U ≃+ TorsionCoords I N)
  (β : killedBy N H ≃+ ZMod N × ZMod N)
  (f : Col I (PairIndex I) ≃ Fin n)
  (lift : I → U →+ T) (pure : H → T) (ht : ∀ v, N • v = 0 → N • pure v = 0)
local notation "Idx" => I ⊕ (Bool × Fin 2)
local notation "G" => Multiplicative (Fin n → ZMod N)

include ht in
theorem gridOrbitVector (p : U) (hq : N • q = p) :
    let rows := hpOrbitInput q basis β f.symm
    let Y : Idx → T := Sum.elim (fun i => lift i q) (fun _ => 0)
    let Z : G → Idx → T := fun y => combined (fun i => lift i (rows y).2.1)
      (fun s i => pure ((rows y).2.2 s i))
    (∀ i, N • Y (.inl i) = lift i p) ∧
    ∃ tors : G → Idx → T, (∀ y i, N • tors y i = 0) ∧
      ∀ y i, Z y i = gridPeriodCount I (columnSplit I N (y.toAdd ∘ f)).1.1.val i • Y i + tors y i := by
  intro rows Y Z
  refine ⟨fun i => (map_nsmul (lift i) N q).symm.trans (congrArg (lift i) hq),
    fun y => Sum.elim (fun i => lift i (basis.symm (columnSplit I N (y.toAdd ∘ f)).1.2).val)
      (fun a => pure ((rows y).2.2 a.1 a.2)),?_,?_⟩
  · intro y i
    cases i with
    | inl i =>
      let x := basis.symm (columnSplit I N (y.toAdd ∘ f)).1.2
      change N • lift i x.val = 0
      rw [← map_nsmul,show N • x.val = 0 from x.property,map_zero]
    | inr a =>
      apply ht
      let X := (columnSplit I N (y.toAdd ∘ f)).2
      let M := if a.1 then X.2 else X.1
      exact (β.symm (M 0 a.2,M 1 a.2)).property
  · intro y i
    cases i with
    | inl i =>
      let m := (columnSplit I N (y.toAdd ∘ f)).1
      change lift i (m.1.val • q + (basis.symm m.2).val) =
        m.1.val • lift i q + lift i (basis.symm m.2).val
      rw [map_add,map_nsmul]
    | inr a =>
      change pure ((rows y).2.2 a.1 a.2) = gridPeriodCount I (columnSplit I N (y.toAdd ∘ f)).1.1.val (.inr a) • (0 : T) + pure ((rows y).2.2 a.1 a.2)
      rw [smul_zero,zero_add]
#print axioms gridOrbitVector
end
end Q484.Height
