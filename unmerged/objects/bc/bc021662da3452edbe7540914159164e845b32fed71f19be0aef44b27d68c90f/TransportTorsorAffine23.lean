import Q484.CrystalFull.TransportFractionModPlane
namespace Q484.CrystalFull
open Q484.Crystal MvPolynomial
universe u
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency true
variable {O k U W : Type u} [CommRing O] [Field k] [Algebra O k] [CommRing U] [CommRing W]

theorem torsorAffine23 (X : WeierstrassCurve.Affine O)
    (Y : WeierstrassCurve.Affine k) (eq : Y = X.map (algebraMap O k))
    (hO : Function.Surjective (algebraMap O k))
    [Algebra X.CoordinateRing U] [Algebra Y.CoordinateRing W]
    (d₀ : X.CoordinateRing) (e : Y.CoordinateRing)
    [IsLocalization.Away d₀ U] [IsLocalization.Away e W]
    (hd : HEq ((traceCurveExtension X k).affine d₀) e)
    (g : U →+* W)
    (hg : ∀ z, g (algebraMap X.CoordinateRing U z) =
      algebraMap Y.CoordinateRing W (eq.symm ▸ (traceCurveExtension X k).affine z))
    (t : Fin 2 → U) (w : Fin 2 → W) (ht : ∀ i, g (t i) = w i) :
    ∃ (P D : Fin 2 → MvPolynomial (Fin 2) O)
      (T E : Fin 2 → MvPolynomial (Fin 2) k),
      (∀ i, map (algebraMap O k) (P i) = T i) ∧ (∀ i, map (algebraMap O k) (D i) = E i) ∧
      (∀ i, t i * algebraMap X.CoordinateRing U
        (eval₂Hom (algebraMap O X.CoordinateRing) ![traceFrobX X,traceFrobY X] (D i)) =
        algebraMap X.CoordinateRing U
        (eval₂Hom (algebraMap O X.CoordinateRing) ![traceFrobX X,traceFrobY X] (P i))) ∧
      (∀ i, w i * algebraMap Y.CoordinateRing W
        (eval₂Hom (algebraMap k Y.CoordinateRing) ![traceFrobX Y,traceFrobY Y] (E i)) =
        algebraMap Y.CoordinateRing W
        (eval₂Hom (algebraMap k Y.CoordinateRing) ![traceFrobX Y,traceFrobY Y] (T i))) ∧
      (∀ i, IsUnit (algebraMap X.CoordinateRing U
        (eval₂Hom (algebraMap O X.CoordinateRing) ![traceFrobX X,traceFrobY X] (D i)))) := by
  subst Y
  have hd' := eq_of_heq hd
  let ρ := algebraMap O k
  let f := (traceCurveExtension X k).affine.toRingHom
  have hf := transport_plane_affine_base k X
  have gen := transport_plane_affine X
  have gen' := transport_plane_affine (X.map (algebraMap O k))
  have zero := transport_plane_affine_kernel X k hO
  let a := eval₂Hom (algebraMap O X.CoordinateRing) ![traceFrobX X,traceFrobY X]
  let b := (eval₂Hom (algebraMap k (WeierstrassCurve.Affine.CoordinateRing (X.map ρ))) ![traceFrobX (X.map ρ),traceFrobY (X.map ρ)]).comp (MvPolynomial.map ρ)
  obtain ⟨D,hD⟩ := gen d₀
  have hE : b D = e := (hf D).symm.trans ((congrArg f hD).trans hd')
  letI : IsLocalization.Away (a D) U := by change a D = d₀ at hD; rw [hD]; infer_instance
  letI : IsLocalization.Away (b D) W := by rw [hE]; infer_instance
  have idm (P : MvPolynomial (Fin 2) O) : map (RingHom.id O) P = P := by
    ext i; rw [coeff_map]; rfl
  have hP (P) : RingHom.id W (algebraMap (WeierstrassCurve.Affine.CoordinateRing (X.map ρ)) W (b P)) =
      algebraMap (WeierstrassCurve.Affine.CoordinateRing (X.map ρ)) W (f (a (map (RingHom.id O) P))) := by
    rw [idm]; exact congrArg (algebraMap (WeierstrassCurve.Affine.CoordinateRing (X.map ρ)) W) (hf P).symm
  obtain ⟨P,D₀,T,E,h₁,h₂,h₃,h₄,h₅⟩ :=
    transport_fraction_charts ρ (RingHom.id O) a b D D (by rw [idm]) e f g (RingHom.id W)
      ((congrArg f hD).trans hd') hg (by
        intro z
        obtain ⟨P,hP'⟩ := gen' z
        obtain ⟨Q,hQ⟩ := MvPolynomial.map_surjective ρ hO P
        exact ⟨Q,by unfold b; rw [RingHom.comp_apply,hQ];exact hP'⟩)
      (by rw [hE]; rfl) hP zero t w ht
  exact ⟨P,D₀,fun i => map ρ (T i),fun i => map ρ (E i),
    by simpa only [idm] using h₁,by simpa only [idm] using h₂,h₃,h₄,h₅⟩
#print axioms torsorAffine23
end Q484.CrystalFull

