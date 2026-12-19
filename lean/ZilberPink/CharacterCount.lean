import ZilberPink.CharacterReduction
import ZilberPink.YGLowFibers

/-!
# Separation of low-energy lifts and the reduced degree
-/

namespace ZilberPink.Energy.Characters

open Function Set Filter
open scoped Topology
noncomputable section

open PathCover Cut Hermitian

variable {B : Type*} [TopologicalSpace B] {q : ℕ} (D : Family B q)

variable [LocPathConnectedSpace B] (m : ℕ) (b : (D.sheets ℤ).Total)
    {r : ℕ} (hb : Positive (D.X b.proj) r b.label)

namespace Family

/-- The core trace bound is strictly below the precision threshold. -/
def Separates (X : Plane) (r m : ℕ) (E : ℝ) : Prop :=
  ∃ t, PuncturedLine X.cover X.P (point X.w) t ∧
    shortBound r X.P.card t (16*E) < ((m:ℝ)-1)*Real.log 2

include hb in
theorem separated {u v : (D.system b).Total} {E : ℝ}
    (hs : Separates (D.X u.proj) r m E)
    (hu : D.energy b r u ≤ E) (hv : D.energy b r v ≤ E)
    (he : D.reduce m b u = D.reduce m b v) : u = v := by
  obtain ⟨x,u⟩ := u
  obtain ⟨y,v⟩ := v
  have hx : x = y := congrArg Sheets.Total.proj he
  subst y
  have h : (fun a => (u.val a : ZMod (2^m))) = fun a => (v.val a : ZMod (2^m)) :=
    congrArg Subtype.val (eq_of_heq (Sheets.Total.mk.inj he).2)
  obtain ⟨t,H,hm⟩ := hs
  have hh := H.low_energy_unique ((D.positive b r hb ⟨x,u⟩).scalar H hu)
    ((D.positive b r hb ⟨x,v⟩).scalar H hv)
    (fun a => (ZMod.intCast_eq_intCast_iff _ _ _).mp (congrFun h a)) hm
  exact congrArg (Sheets.Total.mk x) (Subtype.ext hh)

variable (π : B → ℂ)

def reducedFiber (z : ℂ) : Set (D.system (D.reduced m b)).Total := {u | π u.proj = z}

include hb in
theorem low_fibers {A : PlaneAtlas (D.system b).Total} (hA : ∀ u, A.proj u = π u.proj)
    {S : Set ℂ} {E : ℝ} {d : ℕ} (hs : ∀ x, π x ∈ S → Separates (D.X x) r m E)
    (hc : ∀ z ∈ S, (D.reducedFiber m b π z).Finite ∧ (D.reducedFiber m b π z).ncard ≤ d) :
    A.LowFibers (D.energy b r) S E d := by
  intro z hz
  let T := A.lowFiber (D.energy b r) E z
  have h : MapsTo (D.reduce m b) T (D.reducedFiber m b π z) :=
    fun u hu => (hA u).symm.trans hu.1
  have hi : InjOn (D.reduce m b) T := fun u hu _ hv he =>
    D.separated m b hb (hs u.proj (by rw [← hA,hu.1]; exact hz)) hu.2 hv.2 he
  have hf := (hc z hz).1.subset h.image_subset
  exact ⟨hf.of_finite_image hi,hi.ncard_image.symm.le.trans
    ((ncard_le_ncard h.image_subset (hc z hz).1).trans (hc z hz).2)⟩

end Family

end
end ZilberPink.Energy.Characters
