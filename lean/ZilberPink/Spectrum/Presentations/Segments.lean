import ZilberPink.Spectrum.Presentations.Mesh
import ZilberPink.Spectrum.Presentations.MeshLaws
import ZilberPink.Spectrum.Presentations.Distance
import ZilberPink.YYVolumeDistance

/-!
# Recovering midpoint distances from original volume tests

The laws of the mesh approximation relative to each endpoint
come from the same one-dimensional law. The squared midpoint
inequality gives the displacement bound of the manuscript,
Appendix A.3. See also §B3 of OpenAI, *Adelic comparison for
tensors and Hodge filtrations*.
-/

namespace ZilberPink.Spectrum.Presentation.Shifted
open Transport Trace.Rectangle Filter
noncomputable section
variable {α : Type*} {L : Ultrafilter α} {X : Type*} [Lattice X] (T : Shifted L X) (O x y : X)
local notation "c" => Asymptotic.const (L : Filter α)

theorem mesh_mirror (M : Mesh) : T.mesh y x M.mirror = T.mesh x y M := by
  apply le_antisymm
  · apply Finset.sup'_le
    intro r hr
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hr
    rw [neg_neg,inf_comm]
    exact Finset.le_sup' (fun s => T.sh s x ⊓ T.sh (-s) y) hv
  apply Finset.sup'_le
  intro r hr
  have he := Finset.le_sup' (fun s => T.sh s y ⊓ T.sh (-s) x) (Finset.mem_image_of_mem Neg.neg hr)
  rw [neg_neg,inf_comm] at he
  exact he

theorem cat0 : Curvature.CAT0 (T.Complete O) := (T.volume O).completion_cat0

theorem midpoints : HasMidpoints (T.Complete O) := (T.volume O).completion

variable {T O x y} (H : T.Tails O x) (K : T.Tails O y) (M : Mesh)

local notation "P" => Shifted.laws T O
local notation "q" => RelativeLaws.law (Shifted.laws T O) H.point K.point

theorem first_law : (P).law H.point (H.mesh K M).point = M.firstLaw q := by
  apply Law.ext_test
  intro s
  apply Asymptotic.const_injective (L : Filter α)
  rw [← H.call_eq (H.mesh K M) s,Mesh.firstLaw,Law.transformed_test]
  exact T.call_mesh x y M _ (H.call_eq K) s

theorem last_law : (P).law K.point (H.mesh K M).point = M.lastLaw q := by
  have hr t : T.call y x t = c ((q).reflect.test false t) := by
    rw [Law.reflect_test,(P).reverse]
    exact K.call_eq H t
  apply Law.ext_test
  intro s
  apply Asymptotic.const_injective (L : Filter α)
  rw [← K.call_eq (H.mesh K M) s,Mesh.lastLaw_test,← T.mesh_mirror x y M]
  exact T.call_mesh y x M.mirror _ hr s

theorem displacement {m : T.Complete O} (hm : Midpoint H.point K.point m) :
    dist m (H.mesh K M).point ≤ M.error q := by
  have hd := hm (H.mesh K M).point
  rw [← (P).second H.point K.point,← (P).second H.point (H.mesh K M).point,
    ← (P).second K.point (H.mesh K M).point,first_law,last_law,← M.error_identity] at hd
  apply (sq_le_sq₀ dist_nonneg (show 0 ≤ M.error q from Real.sqrt_nonneg _)).mp
  linarith only [hd]

/-- A pair of lattices in the component of the specified anchor. -/
structure Ends (T : Shifted L X) (O : X) where
  start : X
  finish : X
  left : T.Tails O start
  right : T.Tails O finish

namespace Ends
variable (A B : T.Ends O)

def law : Law := (P).law A.left.point A.right.point

def center := (T.midpoints O).half A.left.point A.right.point

def approx (m : Mesh) := (A.left.mesh A.right m).point

theorem bound (m : Mesh) : dist A.center (A.approx m) ≤ m.error A.law :=
  displacement A.left A.right m ((T.midpoints O).mid A.left.point A.right.point)

def segments : Segments where
  endpoints i := if i then B.law else A.law
  midpoints := (P).law A.center B.center
  volumeTest m rev z := ((P).law (A.approx m) (B.approx m)).test rev z
  displacement m rev z _ := by
    have hf := (P).compare A.center B.center (A.approx m) (B.approx m) z
    have hr := (P).compare B.center A.center (B.approx m) (A.approx m) z
    rw [abs_sub_comm]
    cases rev
    · exact hf.trans (add_le_add (A.bound m) (B.bound m))
    rw [(P).reverse,(P).reverse,add_comm]
    exact hr.trans (add_le_add (B.bound m) (A.bound m))

theorem second : (A.segments B).midpoints.second = dist A.center B.center ^ 2 := (P).second _ _

end Ends
end
end ZilberPink.Spectrum.Presentation.Shifted
