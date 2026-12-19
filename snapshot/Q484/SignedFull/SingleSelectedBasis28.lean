import Q484.SignedFull.SingleStageStopped24
import Q484.HeightFull.Rank61SingleStage
import Q484.General.Section
namespace Q484.HeightGrid
open Q484.Height Q484.Readout Q484.Crystal Q484.Stopping
open scoped Classical
set_option maxHeartbeats 4000000
theorem singleSelectedBasis28 {I J : Type} {k n height : ℕ}
    (V : Submodule ℚ ((Fin k → Col I J) → ℚ))
    (W : Submodule ℚ ((Fin k → SingleCol I J) → ℚ))
    (sel : ∀ x ∈ V, selectTensor ℚ k x ∈ W)
    (diag : ∀ x ∈ W, diagonalTensor ℚ k x ∈ V)
    (inv : ∀ x ∈ V, diagonalTensor ℚ k (selectTensor ℚ k x) = x)
    (B : Module.Basis (Fin n) ℤ (rationalLattice V))
    (hb : ∀ i a, |(B i).val a| ≤ (2:ℤ)^height)
    (hs : V = Submodule.span ℚ (Set.range fun i => fun a => ((B i).val a : ℚ))) :
    ∃ v : Module.Basis (Fin n) ℤ (rationalLattice W),
      (∀ i a, |(v i).val a| ≤ (2:ℤ)^height) ∧
      W = Submodule.span ℚ (Set.range fun i => fun a => ((v i).val a : ℚ)) := by
  let τ : rationalLattice V ≃ₗ[ℤ] rationalLattice W :=
    { toFun := fun x => ⟨selectTensor ℤ k x.val,
        sel (fun a => (x.val a : ℚ)) x.property⟩
      invFun := fun x => ⟨diagonalTensor ℤ k x.val,
        diag (fun a => (x.val a : ℚ)) x.property⟩
      left_inv := by
        intro x
        apply Subtype.ext
        funext a
        have h := congrFun (inv (fun t => (x.val t : ℚ)) x.property) a
        change (x.val (selectCol ∘ collapseCol ∘ a) : ℚ) = (x.val a : ℚ) at h
        change x.val (selectCol ∘ collapseCol ∘ a) = x.val a
        exact_mod_cast h
      right_inv := by
        intro x
        exact Subtype.ext (select_diagonalTensor ℤ k x.val)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine ⟨B.map τ,fun i a => hb i (selectCol ∘ a),?_⟩
  have he : W = V.map (selectTensor ℚ k) := by
    apply le_antisymm
    · intro x hx
      exact ⟨diagonalTensor ℚ k x,diag x hx,select_diagonalTensor ℚ k x⟩
    · rintro _ ⟨x,hx,rfl⟩
      exact sel x hx
  calc
    W = V.map (selectTensor ℚ k) := he
    _ = (Submodule.span ℚ (Set.range fun i => fun a => ((B i).val a : ℚ))).map
        (selectTensor ℚ k) := congrArg (fun T : Submodule ℚ ((Fin k → Col I J) → ℚ) =>
          T.map (selectTensor ℚ k)) hs
    _ = _ := by
      rw [Submodule.map_span]
      congr 1
      ext x
      constructor
      · rintro ⟨_,⟨i,rfl⟩,rfl⟩
        exact ⟨i,rfl⟩
      · rintro ⟨i,rfl⟩
        exact ⟨_,⟨i,rfl⟩,rfl⟩
#print axioms singleSelectedBasis28
theorem singleDiagonalBasis28 {I J : Type} {k height : ℕ}
    (V : Submodule ℚ ((Fin k → Col I J) → ℚ))
    (inv : ∀ x ∈ V, diagonalTensor ℚ k (selectTensor ℚ k x) = x)
    (basis : ∃ n : ℕ, ∃ B : Module.Basis (Fin n) ℤ (rationalLattice V),
      (∀ i a, |(B i).val a| ≤ (2:ℤ)^height) ∧
      V = Submodule.span ℚ (Set.range fun i => fun a => ((B i).val a : ℚ))) :
    let W := V.comap (diagonalTensor ℚ k)
    ∃ n : ℕ, ∃ v : Module.Basis (Fin n) ℤ (rationalLattice W),
      (∀ i a, |(v i).val a| ≤ (2:ℤ)^height) ∧
      W = Submodule.span ℚ (Set.range fun i => fun a => ((v i).val a : ℚ)) := by
  intro W
  obtain ⟨n,B,hb,hs⟩ := basis
  refine ⟨n,singleSelectedBasis28 V W ?_ (fun _ hx => hx) inv B hb hs⟩
  intro x hx
  change diagonalTensor ℚ k (selectTensor ℚ k x) ∈ V
  rw [inv x hx]
  exact hx
#print axioms singleDiagonalBasis28
end Q484.HeightGrid
