import Q484.CrystalFull.TransportOpenBezoutThree
import Q484.CrystalFull.TransportOpenFiniteRead
namespace Q484.Crystal
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]
set_option maxHeartbeats 3300000
set_option backward.isDefEq.respectTransparency true

def transportOpenRead (V : WeierstrassCurve.Affine k)
    (s t b e d : K) (B : pdInfinityRing V) (E D : V.CoordinateRing) : Prop :=
  ∃ (i : V.CoordinateRing →ₐ[k] K) (j : pdInfinityRing V →ₐ[k] K),
    Function.Injective i ∧ Function.Injective j ∧
    i (traceFrobX V) = s ∧ i (traceFrobY V) = t ∧
    j (traceFrobT V) = s/t ∧ j (traceFrobZ V) = t⁻¹ ∧ j B = b ∧ i E = e ∧ i D = d

theorem transport_open_read_both {V V' : WeierstrassCurve.Affine k} (h : V = V')
    {s t b e d b' e' d' : K} {B : pdInfinityRing V} {E D : V.CoordinateRing}
    {B' : pdInfinityRing V'} {E' D' : V'.CoordinateRing}
    (L : transportOpenRead V s t b e d B E D)
    (R : transportOpenRead V' s t b' e' d' B' E' D')
    (hb : b = b') (he : e = e') (hd : d = d') :
    HEq B B' ∧ HEq E E' ∧ HEq D D' := by
  obtain ⟨i,j,hi,hj,hx,hy,ht,hz,hB,hE,hD⟩ := L
  obtain ⟨i',j',_,_,hx',hy',ht',hz',hB',hE',hD'⟩ := R
  exact transport_open_read_heq V V' h i j i' j' hi hj (hx.trans hx'.symm) (hy.trans hy'.symm)
    (ht.trans ht'.symm) (hz.trans hz'.symm) B E D B' E' D'
    (hB.trans (hb.trans hB'.symm)) (hE.trans (he.trans hE'.symm)) (hD.trans (hd.trans hD'.symm))

variable {O M F : Type u} [CommRing O] [Field M] [Field F] [Algebra O M] [Algebra O F] [Algebra F K]

theorem transport_open_read_arm (A : Subring O) [Algebra A k]
    (W : WeierstrassCurve.Affine A)
    (u : W.CoordinateRing →ₐ[A] M) (v : pdInfinityRing W →ₐ[A] M)
    (U : WeierstrassCurve.Affine O)
    (m : U.CoordinateRing →ₐ[O] M) (n : pdInfinityRing U →ₐ[O] M)
    (p : (U.map (algebraMap O F)).CoordinateRing →ₐ[F] K)
    (q : pdInfinityRing (U.map (algebraMap O F)) →ₐ[F] K)
    (x y : M) (s t : K)
    (ux : u (traceFrobX W) = x) (uy : u (traceFrobY W) = y)
    (vt : v (traceFrobT W) = x/y) (vz : v (traceFrobZ W) = y⁻¹)
    (mx : m (traceFrobX U) = x) (my : m (traceFrobY U) = y)
    (nt : n (traceFrobT U) = x/y) (nz : n (traceFrobZ U) = y⁻¹)
    (px : p (traceFrobX (U.map (algebraMap O F))) = s)
    (py : p (traceFrobY (U.map (algebraMap O F))) = t)
    (qt : q (traceFrobT (U.map (algebraMap O F))) = s/t)
    (qz : q (traceFrobZ (U.map (algebraMap O F))) = t⁻¹)
    (hc : ∀ r : A, algebraMap F K (algebraMap O F (r:O)) = algebraMap k K (algebraMap A k r))
    (V : WeierstrassCurve.Affine k) (eq : W.map (algebraMap A k) = V)
    (i : V.CoordinateRing →ₐ[k] K) (j : pdInfinityRing V →ₐ[k] K)
    (hi : Function.Injective i) (hj : Function.Injective j)
    (ix : i (traceFrobX V) = s) (iy : i (traceFrobY V) = t)
    (jt : j (traceFrobT V) = s/t) (jz : j (traceFrobZ V) = t⁻¹) :
    let R := Algebra.adjoin O ({x,y} : Set M)
    let S := Algebra.adjoin O ({x/y,y⁻¹} : Set M)
    ∀ (f : R →+* Algebra.adjoin F ({s,t} : Set K))
      (g : S →+* Algebra.adjoin F ({s/t,t⁻¹} : Set K)),
      (∀ (a : R) c, (a:M) = m c → (f a : K) = p ((traceCurveExtension U F).affine c)) →
      (∀ (b : S) c, (b:M) = n c → (g b : K) = q ((traceCurveExtension U F).infinity c)) →
      ∀ (b : pdInfinityRing W) (e d : W.CoordinateRing) (B : S) (E D : R),
      v b = (B:M) → u e = (E:M) → u d = (D:M) →
      transportOpenRead (W.map (algebraMap A k)) s t (g B : K) (f E : K) (f D : K)
        ((traceCurveExtension W k).infinity b) ((traceCurveExtension W k).affine e)
        ((traceCurveExtension W k).affine d) := by
  subst V
  intro R S f g ef eg b e d B E D hb he hd
  let X : R := ⟨x,Algebra.subset_adjoin (by simp)⟩
  let Y : R := ⟨y,Algebra.subset_adjoin (by simp)⟩
  let T : S := ⟨x/y,Algebra.subset_adjoin (by simp)⟩
  let Z : S := ⟨y⁻¹,Algebra.subset_adjoin (by simp)⟩
  let ff := (Algebra.adjoin F ({s,t} : Set K)).val.toRingHom.comp f
  let gg := (Algebra.adjoin F ({s/t,t⁻¹} : Set K)).val.toRingHom.comp g
  let P := traceCurveExtension U F
  refine ⟨i,j,hi,hj,ix,iy,jt,jz,transport_open_descend_three A W u v i j R S ff gg
    ?_ ?_ X Y T Z ux uy vt vz ?_ ?_ ?_ ?_ b e d B E D hb he hd⟩
  · intro r
    have h := ef (algebraMap O R (r:O)) (algebraMap O U.CoordinateRing (r:O)) (m.commutes _).symm
    rw [P.affine.commutes,IsScalarTower.algebraMap_apply O F (U.map (algebraMap O F)).CoordinateRing,
      p.commutes,hc] at h
    exact h
  · intro r
    have h := eg (algebraMap O S (r:O)) (algebraMap O (pdInfinityRing U) (r:O)) (n.commutes _).symm
    rw [P.infinity.commutes,IsScalarTower.algebraMap_apply O F (pdInfinityRing (U.map (algebraMap O F))),
      q.commutes,hc] at h
    exact h
  · have h := ef X _ mx.symm
    rw [P.x] at h
    exact h.trans (px.trans ix.symm)
  · have h := ef Y _ my.symm
    rw [P.y] at h
    exact h.trans (py.trans iy.symm)
  · have h := eg T _ nt.symm
    rw [P.t] at h
    exact h.trans (qt.trans jt.symm)
  · have h := eg Z _ nz.symm
    rw [P.z] at h
    exact h.trans (qz.trans jz.symm)

#print axioms transport_open_read_arm
#print axioms transport_open_read_both
end Q484.Crystal
