import Q484.Spectral.N6PortWords
import Q484.Spectral.PositivePlacementData

namespace Q484.Spectral
open Real Q484.Tensor
open scoped Classical
noncomputable section
attribute [local instance] FixedPorts.positive LatticePorts.positive
set_option maxHeartbeats 2400000
set_option maxRecDepth 8000
variable {r R : ℕ} {J : Type} [Fintype J] (P : ∀ R, J → FixedPorts r R)
    {S : Type} [Fintype S] (snap : ↥(latticeLocations (P R)) → S)

def n6PortSite (u : N6Port P R) : S :=
  snap (latticeFreeLocation (P R) u.1 u.2.1 u.2.2.2)

abbrev n6PortDim (u : N6Port P R) := ZMod (P R u.1).m

private theorem n6ReadMono (Q : OrdinarySystem S)
    (E F : S → Type) [∀ s, Fintype (E s)] [∀ s, Fintype (F s)]
    (read : ∀ s, E s → F s) (U : (∀ s, F s) → ℂ) :
    Q.value E (fun z => U (fun s => read s (z s))) ≤ Q.value F U := by
  let M : ∀ s, Matrix (E s) (F s) ℂ := fun s z w => if w = read s z then 1 else 0
  have eq : contractSites M U = fun z => U (fun s => read s (z s)) := by
    funext z
    unfold contractSites
    rw [Finset.sum_eq_single (fun s => read s (z s))]
    · simp [M]
    · intro w _ hw
      obtain ⟨s,hs⟩ := not_forall.mp (mt funext hw)
      rw [Finset.prod_eq_zero (Finset.mem_univ s) (by simp [M,hs]), zero_mul]
    · simp
  rw [← eq]
  exact Q.mono E F M U

theorem n6PortPrice [Nonempty S] {T : ImageTarget} (data : PositivePlacementData T)
    (q : S → T.Y)
    (V : (∀ s, incidenceBasis snap (latticeBoundaryAlphabet (P R)) s) → ℂ) (hv : V ≠ 0) :
    T.cost (N6Port P R) (q ∘ n6PortSite P snap) (n6PortDim P)
      (fun w => V ((n6PortWords P snap).symm w)) =
    T.cost S q (incidenceBasis snap (latticeBoundaryAlphabet (P R))) V := by
  let D := incidenceBasis snap (latticeBoundaryAlphabet (P R))
  let B := incidenceBasis (n6PortSite P snap) (n6PortDim P)
  let W : (∀ u : N6Port P R, n6PortDim P u) → ℂ := fun w => V ((n6PortWords P snap).symm w)
  have hw : W ≠ 0 := by
    intro hh
    apply hv
    funext w
    simpa only [W, Equiv.symm_apply_apply, Pi.zero_apply] using congrFun hh (n6PortWords P snap w)
  obtain ⟨s⟩ := (inferInstance : Nonempty S)
  by_cases pos : ∃ a b, 0 < T.dist (q a) (q b)
  · obtain ⟨a,b,hab⟩ := pos
    letI : Nontrivial S := ⟨a,b,fun he => by subst b; rw [data.self] at hab; exact lt_irrefl _ hab⟩
    obtain ⟨Q,t,_,price⟩ := data.positive S q ⟨a,b,hab⟩
    let G := incidenceTensor (n6PortSite P snap) (n6PortDim P) W
    have hg : G ≠ 0 := by
      intro he
      apply hw
      funext w
      exact congrFun he (incidenceEquiv (n6PortSite P snap) (n6PortDim P) w)
    let f : ∀ s, D s → B s := fun _ z u =>
      z ⟨latticeFreeLocation (P R) u.val.1 u.val.2.1 u.val.2.2.2,u.property⟩
        u.val.1 u.val.2.2.1 u.val.2.1 u.val.2.2.2.property
    let g : ∀ s, B s → D s := fun _ z y a k j hy =>
      z ⟨⟨a,j,k,⟨y.val.val,hy⟩⟩,y.property⟩
    have hq : Q.value B G = Q.value D V := by
      apply le_antisymm
      · have he : G = (fun z : ∀ s, B s => V (fun s => g s (z s))) := by
          funext z
          apply congrArg V
          funext t y a k j hy
          rcases y with ⟨y,rfl⟩
          rfl
        rw [he]
        exact n6ReadMono Q B D g V
      · have he : (fun w : ∀ s, D s => G (fun s => f s (w s))) = V := by
          funext w
          change V ((n6PortWords P snap).symm (n6PortWords P snap w)) = V w
          rw [Equiv.symm_apply_apply]
        exact he ▸ n6ReadMono Q D B f G
    have hgroup : T.cost (N6Port P R) (q ∘ n6PortSite P snap) (n6PortDim P) W = T.cost S q B G := by
      convert! data.group S q _ (n6PortSite P snap) (n6PortDim P) W hw using 2 <;> exact Subsingleton.elim _ _
    exact hgroup.trans
      ((price B G hg).trans (by rw [hq, price D V hv]))
  · have zero (I : Type) [Fintype I] (p : I → S) (E : I → Type) [∀ j, Fintype (E j)]
        (U : (∀ j, E j) → ℂ) (hu : U ≠ 0) : T.cost I (q ∘ p) E U = 0 := by
      have hz (a b : S) : T.dist (q a) (q b) = 0 :=
        le_antisymm (not_lt.mp (fun h => pos ⟨a,b,h⟩)) (data.nonneg _ _)
      have h₁ := data.transport I (fun _ => q s) (q ∘ p) E U hu
      have h₂ := data.transport I (q ∘ p) (fun _ => q s) E U hu
      simp only [data.collapse I (q s) E U hu, Function.comp_apply, hz, zero_mul,
        Finset.sum_const_zero, add_zero] at h₁ h₂
      exact le_antisymm h₁ h₂
    exact (zero _ (n6PortSite P snap) _ W hw).trans (zero S id D V hv).symm

#print axioms n6PortPrice
end
end Q484.Spectral





