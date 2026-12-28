(lang dune 2.6)
(using coq 0.2)
(name coq-itree)
(version dev)
(maintainers "Li-yao Xia <lysxia@gmail.com>")
(source (github DeepSpec/InteractionTrees))
(license MIT)

(package
  (name coq-itree)
  (synopsis "Library for representing recursive and impure programs with equational reasoning")
  (depends
    (dune (< 3.24~))
    (coq (or (and (>= 8.14) (< 9.4~)) (= dev)))
    (coq-ext-lib (>= 0.11.1))
    (rocq-coinduction (>= 1.21)))
  (tags ("org:deepspec"))
  (authors
    "Li-yao Xia"
    "Yannick Zakowski"
    "Paul He"
    "Chung-Kil Hur"
    "Gregory Malecha"
    "Steve Zdancewic"
    "Benjamin Pierce")
)

(package
  (name coq-itree-extra)
  (synopsis "Extensions to coq-itree")
  (depends
    (dune (< 3.24~))
    coq
    coq-ext-lib
    rocq-coinduction
    coq-itree)
  (tags ("org:deepspec"))
  (authors
    "Lucas Silver"
    "Irene Yoon"
    "Paul He"
    "Yannick Zakowski"
    "Steve Zdancewic")
)

(generate_opam_files true)
