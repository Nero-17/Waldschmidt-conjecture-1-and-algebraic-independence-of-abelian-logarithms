import Q484.HeightFull.OrbitBaseJetProjective
import Q484.HeightFull.MarkedDeletion
namespace Q484.Height
open Q484.Crystal MarkedProjection
set_option maxHeartbeats 2000000
variable {I E B F : Type} [LinearOrder I] [AddCommGroup E] [AddCommGroup B]
    [Field F] {N d : ℕ} [NeZero N] (Q : E)
    (basis : killedBy N E ≃+ TorsionCoords I N)
    (β : killedBy N B ≃+ ZMod N × ZMod N)
    (idx : Fin d ≃ Col I (PairIndex I))
local notation "G" => Multiplicative (Fin d → ZMod N)

noncomputable def hpOrbitInput (x : G) :=
  let w := x.toAdd ∘ idx.symm
  (w .scalar,orbitMarkedPoint Q basis w,orbitPurePoint β w)

theorem hpOrbitInjective : Function.Injective (hpOrbitInput Q basis β idx) := by
  intro x y h
  let w := x.toAdd ∘ idx.symm
  let v := y.toAdd ∘ idx.symm
  have hs : (columnSplit I N w).1.1 = (columnSplit I N v).1.1 := (show w .scalar = v .scalar from congrArg Prod.fst h)
  have hm : orbitMarkedPoint Q basis w = orbitMarkedPoint Q basis v := congrArg (fun a => a.2.1) h
  have hp : orbitPurePoint β w = orbitPurePoint β v := congrArg (fun a => a.2.2) h
  have hw : w = v := by
    apply (columnSplit I N).injective
    refine Prod.ext (Prod.ext hs ?_) ?_
    · unfold orbitMarkedPoint at hm
      dsimp only at hm
      rw [hs] at hm
      exact basis.symm.injective (Subtype.ext (add_left_cancel hm))
    · have pair (s : Bool) (j : Fin 2) := congrFun (congrFun hp s) j
      apply Prod.ext
      · ext r j
        have he := β.symm.injective (Subtype.ext (pair false j))
        fin_cases r
        · exact congrArg Prod.fst he
        · exact congrArg Prod.snd he
      · ext r j
        have he := β.symm.injective (Subtype.ext (pair true j))
        fin_cases r
        · exact congrArg Prod.fst he
        · exact congrArg Prod.snd he
  apply Multiplicative.toAdd.injective
  funext j
  simpa only [w,v,Function.comp_apply,Equiv.symm_apply_apply] using congrFun hw (idx j)

theorem hpOrbitValues {K : I → Type} (base : E → I → B) (D : ∀ i, K i → B)
    (values : G → Values (F := F) (Labels K)) :
    ∃ a : ZMod N → E → (Bool → Fin 2 → B) → Values (F := F) (Labels K),
      ∀ x : G, let w := x.toAdd ∘ idx.symm
      orbitProjectiveGrid Q basis β idx 1 (projection base D a) x =
        point (Good (combined (base (orbitMarkedPoint Q basis w)) (orbitPurePoint β w))
          (marks D)) (values x) := by
  classical
  let f := hpOrbitInput Q basis β idx
  let a := Function.extend f values (fun _ => values 1)
  refine ⟨fun r z Y => a (r,z,Y),fun x => ?_⟩
  have ha : a (f x) = values x := (hpOrbitInjective Q basis β idx).extend_apply _ _ _
  dsimp only [orbitProjectiveGrid]
  rw [one_zsmul]
  unfold projection
  rw [← ha]
  rfl
#print axioms hpOrbitValues
end Q484.Height

