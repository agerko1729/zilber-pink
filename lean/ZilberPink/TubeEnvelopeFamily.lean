import ZilberPink.TubeEnvelopeDefs
import ZilberPink.TubeEnvelopeChart

/-!
# The pointed family associated to ordered chart coordinates
-/

namespace ZilberPink.Coordinates.TubeModel

open Set Function Energy.Characters RelativeLine Fuchsian.Infinitesimal.Equations
noncomputable section

variable {T : ModelObj} (ht : T.M.StableOverAlgebraics) {j : Fin T.n} (hj : ∀ z, T.M.rep z j ≠ 0)
    (P : Finset ℂ) (s : Fin P.card → Fin T.n) (w : ℂ) (h : ∀ z, z ∈ admissible (j:=j) s w)

def ordered (t : T.M.Points) : Fin P.card ↪ ℂ := ⟨T.M.chart j (T.M.value t) ∘ s,(h _).1⟩

def fromCoordinates : Family T.M.Points P.card where
  X t := ⟨Finset.univ.image (ordered P s w h t),⟨w,by
    rintro hw
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hw
    exact (h _).2 i hi⟩⟩
  basepoint := continuous_const
  sites := ordered P s w h
  cover _ := by simp
  branch _ t := ordered P s w h t
  center _ := rfl
  local_branch _ := Filter.Eventually.of_forall fun _ =>
    ⟨(continuous_pi fun i => (chartSite ht hj (s i)).value.continuous).continuousAt,by simp⟩

def makeEnvelope (b : T.X) (hg : T.M.arithmeticClosure {b} = univ)
    (he : T.M.chart j b ∘ s = numbered P) : Envelope P w where
  T := T
  ht := ht
  j := j
  s := s
  hj := hj
  b := T.M.point b
  generic := hg
  F := fromCoordinates ht hj P s w h
  center := by
    change Finset.univ.image (T.M.chart j b ∘ s) = P
    rw [he,numbered_image]
  mark _ := rfl
  hp _ := rfl
  v i := chartSite ht hj (s i)
  site _ _ := rfl
  injective t := (h (T.M.value t)).1
  presents := (fromCoordinates ht hj P s w h).cover

end
end ZilberPink.Coordinates.TubeModel
