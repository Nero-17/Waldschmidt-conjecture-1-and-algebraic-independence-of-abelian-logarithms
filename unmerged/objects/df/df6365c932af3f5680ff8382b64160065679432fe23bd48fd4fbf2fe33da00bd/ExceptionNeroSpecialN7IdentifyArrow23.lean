import Q484.Crystal.ExceptionNeroSpecialN7RealFour23

namespace Q484.Crystal.NeroFirstCopy
open Q484.Height Q484.MixedSlots Q484.CrystalFull WeierstrassCurve.Affine

theorem specialN7IdentifyArrow23 {K G X Y : Type} [Field K] [DecidableEq K]
    [AddCommGroup G] [AddCommGroup X] [AddCommGroup Y]
    (j : K →+* ℂ) (E W : WeierstrassCurve.Affine K) [E.IsElliptic] [W.IsElliptic]
    [(W.map j).IsElliptic]
    (ga : E.Point ≃+ X) (gb : W.Point ≃+ Y) (u : X →+ Y)
    (exp : ℂ →+ G) (sur : Function.Surjective exp) (ι : E.Point →+ G)
    (exp' : ℂ →+ (W.map j).Point) (ρ : W.Point →+ (W.map j).Point)
    (hρ : Function.Injective ρ)
    (H : AddSubgroup E.Point) [Fintype H] [DecidableEq H]
    (ψ : E.Point →+ W.Point) (hk : ψ.ker = H)
    (coords : ∀ P, P ∉ H →
      affineCoords W (ψ P) false =
        (∑ h : H, affineCoords E (P+h.val) false) -
          ∑ h ∈ Finset.univ.erase (0:H), affineCoords E h.val false ∧
      affineCoords W (ψ P) true = ∑ h : H, affineCoords E (P+h.val) true)
    (comm : ∀ P z, exp z = ι P → exp' z = ρ (ψ P))
    (proj : ∀ P z, exp z = ι P → exp' z = ρ (gb.symm (u (ga P)))) :
    let φ := gb.symm.toAddMonoidHom.comp (u.comp ga.toAddMonoidHom)
    φ = ψ ∧ φ.ker = H ∧
      (∀ P, P ∉ H →
        affineCoords W (φ P) false =
          (∑ h : H, affineCoords E (P+h.val) false) -
            ∑ h ∈ Finset.univ.erase (0:H), affineCoords E h.val false ∧
        affineCoords W (φ P) true = ∑ h : H, affineCoords E (P+h.val) true) := by
  intro φ
  have eq : φ = ψ := by
    apply AddMonoidHom.ext
    intro P
    obtain ⟨z,hz⟩ := sur (ι P)
    exact hρ ((proj P z hz).symm.trans (comm P z hz))
  exact ⟨eq, eq.symm ▸ hk, by rw [eq]; exact coords⟩

#print axioms specialN7IdentifyArrow23
end Q484.Crystal.NeroFirstCopy
