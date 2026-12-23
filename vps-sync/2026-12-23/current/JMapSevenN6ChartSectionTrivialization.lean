import Q484.Projection.VeroneseTransition
import Mathlib.AlgebraicGeometry.Modules.Sheaf

open CategoryTheory AlgebraicGeometry
namespace Q484.Projection
open ProjectiveChart
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000
set_option maxRecDepth 6000

variable {K I : Type} [Field K] {X : Scheme.{0}} (e : X ⟶ space I K)

private abbrev patch (i : I) := e ⁻¹ᵁ U K i

private def localForm (i : I) (P : MvPolynomial I K) : Γ(X, patch e i) :=
  e.app (U K i) (chartEquiv K i (specialize K i P))

private def localRatio (i j : I) : Γ(X, patch e i) :=
  e.app (U K i) (sectionEquiv K i (ratio K i j))

private theorem localFormTransition (i j : I) {a : ℕ} {P : MvPolynomial I K}
    (hp : P.IsHomogeneous a) (W : X.Opens) (hi : W ≤ patch e i) (hj : W ≤ patch e j) :
    X.presheaf.map (homOfLE hi).op (localForm e i P) =
      X.presheaf.map (homOfLE hi).op (localRatio e i j) ^ a *
        X.presheaf.map (homOfLE hj).op (localForm e j P) := by
  have top (k : I) (hk : W ≤ patch e k) : (W.ι ≫ e) ⁻¹ᵁ U K k = ⊤ := by
    rw [Scheme.Hom.comp_preimage]
    apply top_unique
    intro x _
    exact hk x.property
  have res (k : I) (hk : W ≤ patch e k) (s : Γ(space I K, U K k)) :
      W.ι.appLE W ⊤ W.ι_preimage_self.ge
        (X.presheaf.map (homOfLE hk).op (e.app (U K k) s)) =
          Veronese.pull (W.ι ≫ e) k (top k hk) s := by
    change (e.app (U K k) ≫ X.presheaf.map (homOfLE hk).op ≫
      W.ι.appLE W ⊤ W.ι_preimage_self.ge) s = (W.ι ≫ e).appLE (U K k) ⊤ (top k hk).ge s
    rw [Scheme.Hom.map_appLE, Scheme.Hom.comp_appLE]
  apply (ConcreteCategory.bijective_of_isIso (W.ι.appLE W ⊤ W.ι_preimage_self.ge)).1
  unfold localForm localRatio
  rw [map_mul,map_pow,res i hi,res i hi,res j hj]
  exact Veronese.homValue_transition (W.ι ≫ e) i j (top i hi) (top j hj) hp

/-- Original line sheaf L, its degree-a tensor sheaf M, and the local
power maps. The coordinate frames are the fixed pullback identification.
No formula for a general homogeneous section is required as input. -/
theorem n6ChartSectionTrivialization [IsClosedImmersion e] (i : I) (a : ℕ)
    (L M : X.Modules)
    (frame : ∀ j, Γ(L, patch e j))
    (identify : ∀ j k, L.presheaf.map (homOfLE (inf_le_right :
        patch e j ⊓ patch e k ≤ patch e k)).op (frame k) =
      X.presheaf.map (homOfLE (inf_le_left : patch e j ⊓ patch e k ≤ patch e j)).op (localRatio e j k) •
        L.presheaf.map (homOfLE (inf_le_left : patch e j ⊓ patch e k ≤ patch e j)).op (frame j))
    (power : ∀ W : X.Opens, MultilinearMap (RingHom.id ↥Γ(X,W)) (fun _ : Fin a => Γ(L,W)) Γ(M,W))
    (restrictPower : ∀ (V W : X.Opens) (h : W ≤ V) (s : Γ(L,V)),
      M.presheaf.map (homOfLE h).op (power V (fun _ => s)) =
        power W (fun _ => L.presheaf.map (homOfLE h).op s))
    (basis : Function.Bijective (fun r : Γ(X, patch e i) =>
      r • power (patch e i) (fun _ => frame i))) :
    ∃ (pull : {p : MvPolynomial I K // p.IsHomogeneous a} → Γ(M, ⊤))
      (triv : Γ(M, ⊤) → Γ(X, patch e i)),
      (∀ p j, M.presheaf.map (homOfLE (le_top : patch e j ≤ ⊤)).op (pull p) =
        localForm e j p.val • power (patch e j) (fun _ => frame j)) ∧
      (∀ s, triv s • power (patch e i) (fun _ => frame i) =
        M.presheaf.map (homOfLE (le_top : patch e i ≤ ⊤)).op s) ∧
      ∀ p, triv (pull p) = e.app (U K i) (chartEquiv K i (specialize K i p.val)) := by
  classical
  let F : TopCat.Sheaf Ab X := ⟨M.presheaf,M.isSheaf⟩
  have cov : (⊤ : X.Opens) ≤ ⨆ j, patch e j := by
    intro x _
    have hx : e x ∈ ⨆ j : I, U K j := by rw [ProjectiveChart.cover]; trivial
    obtain ⟨j,hj⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨j,hj⟩
  have glue (p : {p : MvPolynomial I K // p.IsHomogeneous a}) :
      ∃ s : Γ(M, ⊤), ∀ j, M.presheaf.map (homOfLE (le_top : patch e j ≤ ⊤)).op s =
        localForm e j p.val • power (patch e j) (fun _ => frame j) := by
    refine (F.existsUnique_gluing' (patch e) ⊤ (fun _ => homOfLE le_top) cov
      (fun j => localForm e j p.val • power (patch e j) (fun _ => frame j)) ?_).exists
    intro j k
    let W := patch e j ⊓ patch e k
    let h : W ≤ patch e j := inf_le_left
    let h' : W ≤ patch e k := inf_le_right
    change M.presheaf.map (homOfLE h).op (localForm e j p.val •
      power (patch e j) (fun _ => frame j)) =
      M.presheaf.map (homOfLE h').op (localForm e k p.val •
      power (patch e k) (fun _ => frame k))
    rw [M.map_smul,M.map_smul,restrictPower,restrictPower,
      localFormTransition e j k p.property W h h']
    let r := X.presheaf.map (homOfLE h).op (localRatio e j k)
    let s := L.presheaf.map (homOfLE h).op (frame j)
    have hk : L.presheaf.map (homOfLE h').op (frame k) = r • s := identify j k
    have hp : power W (fun _ => r • s) = r ^ a • power W (fun _ => s) := by
      simpa using (power W).map_smul_univ (fun _ => r) (fun _ => s)
    rw [hk,hp,← mul_smul,mul_comm]
  choose pull hp using glue
  let equiv := Equiv.ofBijective _ basis
  let triv := fun s : Γ(M, ⊤) => equiv.symm
    (M.presheaf.map (homOfLE (le_top : patch e i ≤ ⊤)).op s)
  refine ⟨pull,triv,hp,fun s => equiv.apply_symm_apply _,?_⟩
  intro p
  unfold triv
  rw [hp]
  exact equiv.symm_apply_apply (localForm e i p.val)

#print axioms n6ChartSectionTrivialization
end
end Q484.Projection
