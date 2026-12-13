# Semantics
well-scoped de Bruijn index로 표현된 람다를 정의하고, 그 계산 의미를 Delay 모나드로 다루는 프로젝트입니다.
delay간의 동일성을 다루는 데에 paco 라이브러리를 사용하고 있습니다.

## 빌드
### opam
```
opam repo add rocq-released https://rocq-prover.org/opam/released
opam install . --deps-only
dune build
```

### Nix
```
nix develop
dune build
```

## 구성
- Fin.v\
  Fin 타입의 정의
- Untyped.v\
  term의 정의, 치환, 베타 축약과 평가 전략, 합류성, CBV 평가기
- Delay.v\
  Delay 모나드의 정의, Strong/Weak bisimulation, Elgot 법칙
- DoNotation.v (현재 미사용중)

## Admitted 증명들
### Untyped.v
- `cbv_eval_unfold`
- `cbv_eval_step`
### Delay.v
- `delay_fmap_eutt_Proper`
- `delay_iter_fixedpoint`
- `delay_iter_natural`
- `delay_iter_dinatural`
- `delay_iter_codiagonal`

## 마일스톤
- [x] 베타 축약의 합류성 증명 (`beta_confluence`)
- [x] Delay의 모나드 법칙 증명
- [ ] Delay 모나드의 Elgot iteration 법칙 4가지
- [ ] Coinductive한 CBV 평가기 정의 및 정확성 증명 (`cbv_eval_spec`)

## AI 사용
- 커밋 분할과 rebase
- 이름 변경
- Notation 레벨 탐색
- Syntax-directed한 증명

## 레퍼런스
- Programming Language Foundations in Agda의 [Substitution](https://plfa.github.io/Substitution), [Confluence](https://plfa.github.io/Confluence)
- [Monadic equational reasoning for while loop in Rocq](https://msp.cis.strath.ac.uk/types2025/slides/TYPES2025-slides28.pdf)
- [paco Tutorial](https://plv.mpi-sws.org/paco/tutorial.html)
- [Interaction trees: representing recursive and impure programs in Coq](https://dl.acm.org/doi/10.1145/3371119)
